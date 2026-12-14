// CompCert v3.18, backend/Stackingproof.v, external call arguments.
// See stacking_frame.mbt for the license. Separate the caller lookup
// (stacking_get_caller_argument) from the external argument rule
// (stacking_transl_external_stack) to reuse it when loading parameters.
// Only the outgoing argument agreement is needed here.

///|
fn prove_stacking_external() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let args = "∀ ls : Linear_locset, ∀ rs : Mach_regset, ∀ m' : Mem, "
  let ms = "stacking_match_stacks(tge, j, cs, cs', sg) → "
  let outgoing = (
    #|lineartyping_agree_outgoing_arguments(sg, ls, linear_parent_locset(cs)) →
    #|m_pred(stacking_stack_contents(j, cs, cs'), m') →
  )
  let pre = stacking_stack_params + args + ms + "stacking_agree_regs(j, ls, rs) → " + outgoing
  let slot = "S(Outgoing, ofs, ty)"
  let locations = "regs_of_rpairs(loc_arguments(sg))"
  let dest = "rs, m', mach_parent_sp(cs')"
  let (reg, stack) = @bool.conj_pair(thm("mach_extcall_arg_rules"))
  let valid = thm("stacking_slot_outgoing_argument_valid")
  // Only the immediate caller supplies outgoing slots. An empty stack
  // admits signatures with register arguments alone.
  lemma("stacking_get_caller_argument", stacking_stack_params + ms + (
    #|(∀ m' : Mem, m_pred(stacking_stack_contents(j, cs, cs'), m') →
    $|(∀ ofs : Int, ∀ ty : Typ, MEM(\{slot}, \{locations}) →
    #|  (∃ v : Val, mach_load_stack(m', mach_parent_sp(cs'), ty, integers_repr(stacking_offset_arg(ofs))) == SOME(v) &&
    $|    val_inject(j, linear_parent_locset(cs)(\{slot}), v))))
  ), seq([
    @tactics.match_mp_tac(thm("stacking_match_stacks_induct")),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      op_meson([thm("stacking_tailcall_no_stack_argument")]),
      seq([gens, @tactics.disch_then(h => {
        let bounds = @bool.conjuncts_rule(h).to_array()[7]
        let at_f = @bool.spec(tm("(f : Linear_function)"), valid)
        seq([
          gens, rw([thm("stacking_stack_contents_cons"), thm("mach_parent_sp"),
            thm("linear_parent_locset")]),
          @tactics.disch_then(frame => seq([
            gens, @tactics.disch_then(loc_in => {
              let bound = @drule.match_mp(bounds)(loc_in)
              let aligned = @drule.match_mp(at_f)(loc_in)
              @tactics.accept_tac(cminorgen_apply("stacking_frame_get_outgoing", [frame, bound, aligned]))
            }),
          ])),
        ])
      })]),
    ])),
  ]))
  lemma("stacking_transl_external_stack", stacking_stack_params + ms + "(" + args + outgoing + (
    $|(∀ ofs : Int, ∀ ty : Typ, MEM(\{slot}, \{locations}) →
    $|  (∃ v : Val, mach_extcall_arg(\{dest}, \{slot}, v) && val_inject(j, ls(\{slot}), v))))
  ), seq([
    gens, @tactics.disch_then(stacks => seq([
      gens, rw([thm("lineartyping_agree_outgoing_arguments")]),
      cminorgen_intros(2, h => seq([
        gens, @tactics.disch_then(loc_in => {
          let found = cminorgen_apply("stacking_get_caller_argument", [stacks, h[1], loc_in])
          let read = @simp.rewrite_rule(@list.List([thm("stacking_offset_arg")]))(found)
          seq([rw([@drule.match_mp(h[0])(loc_in)]), op_meson([read, stack])])
        }),
      ])),
    ])),
  ]))
  lemma("stacking_transl_external_argument", pre + (
    $|(∀ l : Loc, MEM(l, \{locations}) →
    $|  (∃ v : Val, mach_extcall_arg(\{dest}, l, v) && val_inject(j, ls(l), v)))
  ), seq([
    gens, cminorgen_intros(4, h => {
      let regs = cminorgen_apply("stacking_agree_reg", [h[1]])
      let on_stack = cminorgen_apply("stacking_transl_external_stack", [h[0], h[2], h[3]])
      seq([
        gen, @tactics.thenl(cases_on("l", "Loc", "loc"), @list.List([
          op_meson([reg, regs]),
          seq([cases_on("a0", "Slot", "slot"), @tactics.disch_then(loc => seq([
            @tactics.mp_tac(@drule.match_mp(thm("loc_arguments_acceptable_2"))(loc)),
            rw([thm("loc_argument_acceptable")]), op_meson([on_stack, loc]),
          ]))]),
        ])),
      ])
    }),
  ]))
  let incoming = @tactics.prove(tm((
    #|∀ p : Rpair[Loc], ∀ pl : List[Rpair[Loc]], MEM(p, pl) →
    #|  (∀ l : Loc, MEM(l, regs_of_rpair(p)) → MEM(l, regs_of_rpairs(pl)))
  )), op_meson([thm("in_regs_of_rpairs")]))
  let (one, two) = @bool.conj_pair(thm("mach_extcall_arg_pair_rules"))
  lemma("stacking_transl_external_argument_2", pre + (
    #|(∀ p : Rpair[Loc], MEM(p, loc_arguments(sg)) →
    $|  (∃ v : Val, mach_extcall_arg_pair(\{dest}, p, v) && val_inject(j, locmap_getpair(p, ls), v)))
  ), seq([
    gens, cminorgen_intros(4, h => {
      let argument = cminorgen_apply("stacking_transl_external_argument", h)
      seq([
        gen, cases_on("p", "Rpair[Loc]", "rpair"), rw([thm("locmap_getpair")]),
        @tactics.disch_then(at => {
          let params = @drule.match_mp(incoming)(at)
          let terms = @basics.strip_comb(@basics.strip_comb(@kernel.concl(at)).1.unsafe_nth(0)).1.to_array()
          let values = terms.map(x => @drule.match_mp(argument)(
            @simp.rewrite_rule(@list.List([thm("regs_of_rpair"), @lists.thm("MEM")]))(@bool.spec(x, params))))
          if terms.length() == 1 {
            op_meson([values[0], one])
          } else {
            op_meson([values[0], values[1], two, thm("longofwords_inject")])
          }
        }),
      ])
    }),
  ]))
  let incl = @tactics.prove(tm((
    #|∀ p : Rpair[Loc], ∀ ps : List[Rpair[Loc]], ∀ qs : List[Rpair[Loc]],
    #|(∀ x : Rpair[Loc], MEM(x, CONS(p, ps)) → MEM(x, qs)) ==
    #|  (MEM(p, qs) && (∀ x : Rpair[Loc], MEM(x, ps) → MEM(x, qs)))
  )), seq([rw([@lists.thm("MEM")]), op_meson([])]))
  let mapped = "(p : Rpair[Loc]) => locmap_getpair(p, ls)"
  let (nil, cons) = @bool.conj_pair(thm("list_forall2_rules"))
  let init = @bool.conjunct1(thm("val_inject_list_rules"))
  lemma("stacking_transl_external_arguments_rec", pre + (
    #|(∀ locs : List[Rpair[Loc]], (∀ p : Rpair[Loc], MEM(p, locs) → MEM(p, loc_arguments(sg))) →
    $|  (∃ vl : List[Val], list_forall2(mach_extcall_arg_pair(\{dest}), locs, vl) &&
    $|    val_inject_list(j, MAP(\{mapped}, locs), vl)))
  ), seq([
    gens, cminorgen_intros(4, h => {
      let pair = cminorgen_apply("stacking_transl_external_argument_2", h)
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        seq([@tactics.disch_tac, @tactics.exists_tac(tm("(NIL : List[Val])")), rw([@lists.thm("MAP"), nil, init])]),
        seq([
          rw([incl, @lists.thm("MAP")]),
          @tactics.disch_then(parts => @tactics.first_assum(ih => {
            let (first, rest) = @bool.conj_pair(parts)
            let head = @drule.match_mp(pair)(first)
            let tail = @drule.match_mp(ih)(rest)
            @tactics.x_choose_then(tm("(v : Val)"))(a =>
              @tactics.x_choose_then(tm("(vl : List[Val])"))(b => seq([
                @tactics.exists_tac(tm("CONS((v : Val), (vl : List[Val]))")),
                rw([thm("val_inject_list_cons"), @bool.conjunct2(a), @bool.conjunct2(b)]),
                @tactics.match_mp_tac(cons), rw([@bool.conjunct1(a), @bool.conjunct1(b)]),
              ]))(tail))(head)
          })),
        ]),
      ]))
    }),
  ]))
  lemma("stacking_transl_external_arguments", pre + (
    $|(∃ vl : List[Val], mach_extcall_arguments(\{dest}, sg, vl) &&
    $|  val_inject_list(j, MAP(\{mapped}, loc_arguments(sg)), vl))
  ), seq([
    gens, cminorgen_intros(4, h => seq([
      rw([thm("mach_extcall_arguments")]),
      @tactics.match_mp_tac(cminorgen_apply("stacking_transl_external_arguments_rec", h)), rw([]),
    ])),
  ]))
}

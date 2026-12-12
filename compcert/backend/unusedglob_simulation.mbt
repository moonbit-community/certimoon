// CompCert's backend/Unusedglobproof.v (v3.18), SOUNDNESS.
// Regular states and stack frames have zero-offset stack pointers.
// A match carries an injection whose treatment of globals is recorded
// at the bottom of the stack, including when that stack is empty.

///|
let unusedglob_regset = "(Val, Ptree_tree[Val])"

///|
fn define_unusedglob_states() -> Unit raise {
  let rs = unusedglob_regset
  let j = unusedglob_inj
  let prog = unusedglob_program
  let set = unusedglob_set
  let ge = unusedglob_ge
  let tge = unusedglob_tge
  let z = unusedglob_zero
  let args = "(p : \{prog}), (tp : \{prog}), (used : \{set})"
  let frames = "List[Rtl_stackframe]"
  def(
    "unusedglob_regset_inject",
    "∀ j : \{j}, ∀ rs : \{rs}, ∀ trs : \{rs}, unusedglob_regset_inject(j, rs, trs) == (∀ r : Positive, val_inject(j, pmap_get(r, rs), pmap_get(r, trs)))",
  )
  relation("unusedglob_match_stacks", "(\{prog}, \{prog}, \{set}, \{j}, \{frames}, \{frames}, Positive, Positive) -> Bool", [
    "unusedglob_meminj_preserves_globals(p, tp, used, j) && ple(genv_next(\{ge}), bound) && ple(genv_next(\{tge}), tbound) → unusedglob_match_stacks(\{args}, j, NIL, NIL, bound, tbound)",
    "unusedglob_match_stacks(\{args}, j, s, ts, sp, tsp) && (∀ id : Positive, unusedglob_ref_function(f, id) → unusedglob_kept(used, id)) && j(sp) == SOME((tsp, \{z})) && unusedglob_regset_inject(j, rs, trs) && plt(sp, bound) && plt(tsp, tbound) → unusedglob_match_stacks(\{args}, j, CONS(Stackframe(res, f, Vptr(sp, integers_zero), pc, rs), s), CONS(Stackframe(res, f, Vptr(tsp, integers_zero), pc, trs), ts), bound, tbound)",
  ])
  relation("unusedglob_match_states", "(\{prog}, \{prog}, \{set}, Rtl_state, Rtl_state) -> Bool", [
    "unusedglob_match_stacks(\{args}, (j : \{j}), s, ts, sp, tsp) && (∀ id : Positive, unusedglob_ref_function(f, id) → unusedglob_kept(used, id)) && j(sp) == SOME((tsp, \{z})) && unusedglob_regset_inject(j, rs, trs) && mem_inject(j, m, tm) → unusedglob_match_states(\{args}, State(s, f, Vptr(sp, integers_zero), pc, rs, m), State(ts, f, Vptr(tsp, integers_zero), pc, trs, tm))",
    "unusedglob_match_stacks(\{args}, j, s, ts, mem_nextblock(m), mem_nextblock(tm)) && (∀ id : Positive, unusedglob_ref_fundef(fd, id) → unusedglob_kept(used, id)) && val_inject_list(j, args, targs) && mem_inject(j, m, tm) → unusedglob_match_states(\{args}, Callstate(s, fd, args, m), Callstate(ts, fd, targs, tm))",
    "unusedglob_match_stacks(\{args}, j, s, ts, mem_nextblock(m), mem_nextblock(tm)) && val_inject(j, res, tres) && mem_inject(j, m, tm) → unusedglob_match_states(\{args}, Returnstate(s, res, m), Returnstate(ts, tres, tm))",
  ])
}

///|
fn prove_unusedglob_registers() -> Unit raise {
  let rs = unusedglob_regset
  let j = unusedglob_inj
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let reg_inj = thm("unusedglob_regset_inject")
  let regs = "∀ j : \{j}, ∀ rs : \{rs}, ∀ trs : \{rs}, "
  let related = "unusedglob_regset_inject(j, rs, trs)"
  let reg_vals = (name : String) => "MAP((r : Positive) => pmap_get(r, \{name}), l)"
  let val_list = thm("val_inject_list_rules")
  let val = thm("val_inject_rules")
  lemma(
    "unusedglob_regs_inject",
    regs + "\{related} → (∀ l : List[Positive], val_inject_list(j, \{reg_vals("rs")}, \{reg_vals("trs")}))",
    seq([
      gens, rw([reg_inj]), @tactics.disch_tac, @lists.list_induct_tac,
      asm_rw([@lists.thm("MAP"), @bool.conjunct1(val_list), thm("val_inject_list_cons")]),
    ]),
  )
  lemma(
    "unusedglob_set_reg_inject",
    regs + "∀ r : Positive, ∀ v : Val, ∀ v' : Val, \{related} → val_inject(j, v, v') → unusedglob_regset_inject(j, pmap_set(r, v, rs), pmap_set(r, v', trs))",
    seq([
      rw([reg_inj, thm("pmap_gsspec")]), gens,
      @tactics.disch_tac, @tactics.disch_tac, @tactics.gen_tac,
      @tactics.repeat_tac(@class.cond_cases_tac), asm_rw([]), meson([]),
    ]),
  )
  lemma(
    "unusedglob_set_res_inject",
    regs + "∀ res : Builtin_res[Positive], ∀ v : Val, ∀ v' : Val, \{related} → val_inject(j, v, v') → unusedglob_regset_inject(j, regmap_setres(res, v, rs), regmap_setres(res, v', trs))",
    seq([
      gens, cases_on("res", "Builtin_res[Positive]", "builtin_res"),
      rw([thm("regmap_setres"), thm("unusedglob_set_reg_inject")]),
      meson([]),
    ]),
  )
  lemma(
    "unusedglob_regset_inject_incr",
    "∀ j : \{j}, ∀ j' : \{j}, ∀ rs : \{rs}, ∀ trs : \{rs}, \{related} → inject_incr(j, j') → unusedglob_regset_inject(j', rs, trs)",
    seq([rw([reg_inj]), meson([thm("val_inject_incr")])]),
  )
  lemma(
    "unusedglob_regset_undef_inject",
    "∀ j : \{j}, unusedglob_regset_inject(j, pmap_init(Vundef), pmap_init(Vundef))",
    rw([reg_inj, thm("pmap_gi"), val]),
  )
  lemma(
    "unusedglob_init_regs_inject",
    "∀ j : \{j}, ∀ args : List[Val], ∀ args' : List[Val], val_inject_list(j, args, args') → (∀ params : List[Positive], unusedglob_regset_inject(j, rtl_init_regs(args, params), rtl_init_regs(args', params)))",
    g => {
      let empty = rw([
        thm("rtl_init_regs"), reg_inj, thm("pmap_gi"), thm("val_inject_undef_l"),
      ])
      let by_params = @tactics.prove(
        @common.tm("∀ params : List[Positive], ∀ j : \{j}, ∀ args : List[Val], ∀ args' : List[Val], val_inject_list(j, args, args') → unusedglob_regset_inject(j, rtl_init_regs(args, params), rtl_init_regs(args', params))"),
        @tactics.thenl(@lists.list_induct_tac, @list.List([
          empty,
          seq([
            gens, cases_on("args", "List[Val]", "list"), cases_on("args'", "List[Val]", "list"),
            rw([thm("rtl_init_regs"), thm("val_inject_list_nil"), thm("val_inject_list_cons"),
              @ind_types.distinctness("list")]),
            @tactics.first(@list.List([
              seq([
                @tactics.disch_then(parts => {
                  let (head, tail) = @bool.conj_pair(parts)
                  @tactics.first_assum(ih => {
                    let registers = @drule.match_mp(ih)(tail)
                    let set = unusedglob_apply(thm("unusedglob_set_reg_inject"), [registers, head])
                    @tactics.match_accept_tac(set)
                  })
                }),
              ]),
              empty,
            ])),
          ]),
        ])),
      )
      seq([
        gens, @tactics.disch_then(args => @tactics.match_accept_tac(@drule.match_mp(by_params)(args))),
      ])(g)
    },
  )
}

///|
fn prove_unusedglob_stacks() -> Unit raise {
  let programs = unusedglob_programs
  let set = unusedglob_set
  let j = unusedglob_inj
  let s = "List[Rtl_stackframe]"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let match_stack = thm("unusedglob_match_stacks_induct")
  let rules = thm("unusedglob_match_stacks_rules")
  lemma(
    "unusedglob_match_stacks_preserves_globals",
    programs + "∀ used : \{set}, ∀ j : \{j}, ∀ s : \{s}, ∀ ts : \{s}, ∀ bound : Positive, ∀ tbound : Positive, unusedglob_match_stacks(p, tp, used, j, s, ts, bound, tbound) → unusedglob_meminj_preserves_globals(p, tp, used, j)",
    seq([@tactics.match_mp_tac(match_stack), meson([])]),
  )
  lemma(
    "unusedglob_match_stacks_bound",
    programs + "∀ used : \{set}, ∀ j : \{j}, ∀ s : \{s}, ∀ ts : \{s}, ∀ bound : Positive, ∀ tbound : Positive, ∀ bound' : Positive, ∀ tbound' : Positive, unusedglob_match_stacks(p, tp, used, j, s, ts, bound, tbound) → ple(bound, bound') → ple(tbound, tbound') → unusedglob_match_stacks(p, tp, used, j, s, ts, bound', tbound')",
    seq([
      gens,
      @tactics.thenl(
        @tactics.disch_then(tailcall_inversion("unusedglob_match_stacks", [])),
        @list.List([
          seq([
            @tactics.disch_tac, @tactics.disch_tac,
            @tactics.match_mp_tac(@bool.conjunct1(rules)),
            meson([thm("Ple_trans")]),
          ]),
          seq([
            @tactics.disch_tac, @tactics.disch_tac,
            @tactics.match_mp_tac(@bool.conjunct2(rules)),
            @tactics.repeat_tac(@tactics.conj_tac),
            meson([thm("Plt_Ple_trans")]),
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn prove_unusedglob_external_call() -> Unit raise {
  let j = unusedglob_inj
  let ge = "genv_to_senv(\{unusedglob_ge})"
  let tge = "genv_to_senv(\{unusedglob_tge})"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let gen = thm("external_call_mem_inject_gen")
  let globals = thm("unusedglob_globals_symbols_inject")
  lemma(
    "unusedglob_external_call_inject",
    unusedglob_soundness +
    "(∀ ef : External_function, ∀ vargs : List[Val], ∀ m1 : Mem, ∀ t : List[Event], ∀ vres : Val, ∀ m2 : Mem, ∀ f : \{j}, ∀ m1' : Mem, ∀ vargs' : List[Val], unusedglob_meminj_preserves_globals(p, tp, used, f) → external_call(ef, \{ge}, vargs, m1, t, vres, m2) → mem_inject(f, m1, m1') → val_inject_list(f, vargs, vargs') → (∃ f' : \{j}, ∃ vres' : Val, ∃ m2' : Mem, external_call(ef, \{tge}, vargs', m1', t, vres', m2') && val_inject(f', vres, vres') && mem_inject(f', m2, m2') && mem_unchanged_on(loc_unmapped(f), m1, m2) && mem_unchanged_on(loc_out_of_reach(f, m1), m1', m2') && inject_incr(f, f') && inject_separated(f, f', m1, m1')))",
    seq([
      gens, @tactics.disch_then(hv => @tactics.disch_then(ht => {
        let unrestricted = @drule.match_mp(@drule.match_mp(globals)(hv))(ht)
        seq([
          gens,
          @tactics.disch_then(hg => @tactics.disch_then(call => @tactics.disch_then(mi => @tactics.disch_then(args => {
            let symbols = @drule.match_mp(unrestricted)(hg)
            @tactics.match_accept_tac(@drule.match_mp(
              @drule.match_mp(@drule.match_mp(@drule.match_mp(gen)(symbols))(call))(mi),
            )(args))
          })))),
        ])
      })),
    ]),
  )
}

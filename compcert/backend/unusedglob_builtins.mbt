// CompCert's backend/Unusedglobproof.v (v3.18), builtin arguments.
// The induction uses pointwise value injection, including symbol
// addresses for the identifiers referenced by the current argument.

///|
fn prove_unusedglob_builtins() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let arg_eval = "eval_builtin_arg"
  let left = "se, e, sp, m"
  let right = "te, teval, tsp, tm"
  let refs = thm("globals_of_builtin_arg")
  let refs_list = thm("globals_of_builtin_args")
  let rules = @bool.conjuncts_rule(thm("eval_builtin_arg_rules")).to_array()
  let vi = thm("val_inject_rules")
  let apply = unusedglob_apply
  let read = thm("mem_loadv_inject")
  let mem = @lists.thm("MEM")
  let app = @lists.thm("MEM_APPEND")
  let a = "Builtin_arg[Positive]"
  let inj = unusedglob_inj
  let core = "∀ j : \{inj}, ∀ te : Senv, ∀ teval : (Positive) -> Val, ∀ tsp : Val, ∀ tm : Mem, "
  let related =
    "val_inject(j, sp, tsp) → (∀ r : Positive, val_inject(j, e(r), teval(r))) → mem_inject(j, m, tm) → "
  let symbols = (ids : String) =>
    "(∀ id : Positive, ∀ ofs : Word[64], MEM(id, \{ids}) → val_inject(j, senv_symbol_address(se, id, ofs), senv_symbol_address(te, id, ofs)))"
  let premise = "∀ se : Senv, ∀ e : (Positive) -> Val, ∀ sp : Val, ∀ m : Mem, "
  let next = (arg : String, value : String) =>
    "∃ tv : Val, \{arg_eval}(\{right}, \{arg}, tv) && val_inject(j, \{value}, tv)"
  let finish = (value : String, rule : @kernel.Thm, inj : @tactics.Tactic) => seq([
    @tactics.exists_tac(tm(value)),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      @tactics.match_accept_tac(rule), inj,
    ])),
  ])
  let leaves = ["(teval : (Positive) -> Val)((x : Positive))", "Vint(n)", "Vlong(n)", "Vfloat(n)", "Vsingle(n)"]
  let solve_address = (global : Bool, tac : @tactics.ThmTactic) =>
    if global {
      @tactics.first_assum(h => {
        let instantiated = @bool.specl(@list.List([tm("(id : Positive)"), tm("(ofs : Word[64])")]), h)
        tac(instantiated)
      })
    } else {
      @tactics.first_assum(h => tac(@bool.spec(tm("(ofs : Word[64])"),
        @drule.match_mp(thm("offset_ptr_inject"))(h),
      )))
    }
  let load_case = (index : Int, global : Bool) => seq([
    rw([refs, mem]), strip,
    solve_address(global, addr => {
      let exact_address = @simp.rewrite_rule(@list.List([]))(addr)
      tailcall_apply_facts(read, 2, loaded => {
        let exists = @drule.match_mp(loaded)(exact_address)
        @tactics.x_choose_then(tm("(tv : Val)"))(out => {
          let (loaded, result) = @bool.conj_pair(out)
          finish("(tv : Val)", apply(rules[index], [loaded]), @tactics.accept_tac(result))
        })(exists)
      })
    }),
  ])
  let addr_case = (index : Int, global : Bool, value : String) => seq([
    rw([refs, mem]), strip,
    solve_address(global, h => finish(value, rules[index], @tactics.accept_tac(@simp.rewrite_rule(@list.List([]))(h)))),
  ])
  let merge = @tactics.prove(tm(
    "∀ a : Bool, ∀ b : Bool, ∀ c : Bool, (a → b → c) == (a && b → c)",
  ), meson([]))
  let specialize = (h : @kernel.Thm) => @bool.specl(@list.List([
    tm("(j : \{inj})"), tm("(te : Senv)"), tm("(teval : (Positive) -> Val)"),
    tm("(tsp : Val)"), tm("(tm : Mem)"),
  ]), h)
  let from_induction = (left_part : Bool) => @tactics.first_assum(h => {
    let induction_step = @simp.rewrite_rule(@list.List([merge]))(specialize(h))
    let existing = @tactics.first_assum(h => @tactics.accept_tac(h))
    let restrict = seq([
      gens, @tactics.disch_then(occurs => {
        let id = @kernel.rand(@kernel.rator(@kernel.concl(occurs)))
        @tactics.first_assum(whole => {
          let choice = if left_part { @tactics.disj1_tac } else { @tactics.disj2_tac }
          seq([
            @tactics.match_mp_tac(@bool.spec(id, whole)),
            rw([app]), choice, @tactics.accept_tac(occurs),
          ])
        })
      }),
    ])
    seq([
      @tactics.match_mp_tac(induction_step), rw([app]),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
        existing, existing, existing, restrict,
      ])),
    ])
  })
  let binary = (index : Int, x : String, vx : String, y : String, vy : String, op : String, rule : String) => seq([
    rw([refs, app, thm("archi_ptr64")]), strip,
    @tactics.thenl(@tactics.subgoal_then(tm(next(x, vx)), first =>
      @tactics.x_choose_then(tm("(vx' : Val)"))(first_pair =>
        @tactics.thenl(@tactics.subgoal_then(tm(next(y, vy)), second =>
          @tactics.x_choose_then(tm("(vy' : Val)"))(second_pair => {
            let (first_eval, first_inject) = @bool.conj_pair(first_pair)
            let (second_eval, second_inject) = @bool.conj_pair(second_pair)
            let injected = apply(thm(rule), [first_inject, second_inject])
            let target_rule = @simp.rewrite_rule(@list.List([thm("archi_ptr64")]))(rules[index])
            finish("\{op}((vx' : Val), (vy' : Val))", apply(target_rule, [@bool.conj(first_eval, second_eval)]), @tactics.accept_tac(injected))
          })(second)
        ), @list.List([from_induction(false)]))
      )(first)
    ), @list.List([from_induction(true)])),
  ])
  lemma(
    "unusedglob_eval_builtin_arg_inject_gen",
    premise + "∀ a : \{a}, ∀ v : Val, \{arg_eval}(\{left}, a, v) → (\{core}\{related}\{symbols("globals_of_builtin_arg(a)")} → (\{next("a", "v")}))",
    seq([
      @tactics.match_mp_tac(thm("eval_builtin_arg_induct")),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(
        leaves.mapi((index, value) => seq([
          strip, finish(value, rules[index],
            if index == 0 {
              seq([@tactics.first_assum(h => @tactics.accept_tac(@bool.spec(tm("(x : Positive)"), h)))])
            } else {
              @tactics.match_accept_tac(@bool.conjuncts_rule(vi).to_array()[index - 1])
            },
          ),
        ])) + [
          load_case(5, false),
          addr_case(6, false, "val_offset_ptr((tsp : Val), (ofs : Word[64]))"),
          load_case(7, true),
          addr_case(8, true, "senv_symbol_address((te : Senv), (id : Positive), (ofs : Word[64]))"),
          binary(9, "(hi : \{a})", "(vhi : Val)", "(lo : \{a})", "(vlo : Val)", "val_longofwords", "longofwords_inject"),
          binary(10, "(e' : \{a})", "(v1 : Val)", "(sp' : \{a})", "(v2 : Val)", "val_addl", "addl_inject"),
        ],
      )),
    ]),
  )
  let program = unusedglob_programs + "∀ used : \{unusedglob_set}, "
  let rs = unusedglob_regset
  let bindings = "∀ rs : \{rs}, ∀ sp : Positive, ∀ m : Mem, ∀ j : \{inj}, ∀ trs : \{rs}, ∀ tsp : Positive, ∀ tm : Mem, "
  let source = "genv_to_senv(\{unusedglob_ge}), (r : Positive) => pmap_get(r, rs), Vptr(sp, integers_zero), m"
  let target = "genv_to_senv(\{unusedglob_tge}), (r : Positive) => pmap_get(r, trs), Vptr(tsp, integers_zero), tm"
  let guards = "j(sp) == SOME((tsp, \{unusedglob_zero})) → unusedglob_meminj_preserves_globals(p, tp, used, j) → unusedglob_regset_inject(j, rs, trs) → mem_inject(j, m, tm) → "
  let kept = (ids : String) => "(∀ id : Positive, MEM(id, \{ids}) → unusedglob_kept(used, id))"
  let closes = "∃ tv : Val, eval_builtin_arg(\{target}, a, tv) && val_inject(j, v, tv)"
  let reg = thm("unusedglob_regset_inject")
  let val_ptr = thm("val_inject_ptr_l")
  let zero = @equal.gsym(thm("integers_zero"))
  let add_zero = thm("integers_add_zero")
  lemma(
    "unusedglob_eval_builtin_arg_inject",
    program + bindings + "∀ a : \{a}, ∀ v : Val, eval_builtin_arg(\{source}, a, v) → \{guards}\{kept("globals_of_builtin_arg(a)")} → (\{closes})",
    seq([
      gens, @tactics.disch_then(h => {
        let gen = @drule.match_mp(thm("unusedglob_eval_builtin_arg_inject_gen"))(h)
        let target_args = @list.List([
          tm("(j : \{inj})"), tm("genv_to_senv(\{unusedglob_tge})"),
          tm("(r : Positive) => pmap_get(r, (trs : \{rs}))"),
          tm("Vptr((tsp : Positive), integers_zero)"), tm("(tm : Mem)"),
        ])
        let reduce = @simp.rewrite_rule(@list.List([]))
        seq([
          strip, @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([merge]))(reduce(@bool.specl(target_args, gen)))),
          @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
            seq([
              rw([val_ptr]), @tactics.exists_tac(tm("(tsp : Positive)")),
              @tactics.exists_tac(tm(unusedglob_zero)), asm_rw([zero, add_zero]),
            ]),
            meson([reg]),
            meson([]),
            seq([
              rw([thm("senv_symbol_address"), thm("genv_to_senv_fields"), @equal.gsym(thm("genv_symbol_address"))]),
              meson([thm("unusedglob_symbol_address_inject")]),
            ]),
          ])),
        ])
      }),
    ]),
  )
  let list_assumptions = "∀ al : List[\{a}], ∀ vl : List[Val], "
  let list_out = (args : String, vals : String) =>
    "∃ tvl : List[Val], eval_builtin_args(\{target}, \{args}, tvl) && val_inject_list(j, \{vals}, tvl)"
  let source_args = "(al : List[\{a}])"
  let f2 = thm("list_forall2_rules")
  let val_list = thm("val_inject_list_rules")
  let ea = thm("eval_builtin_args")
  let head = "(h : \{a})"
  let tail = "(t : List[\{a}])"
  let head_v = "(head_v : Val)"
  let tail_v = "(tail_v : List[Val])"
  let lemma_arg = thm("unusedglob_eval_builtin_arg_inject")
  lemma(
    "unusedglob_eval_builtin_args_inject",
    program + bindings + list_assumptions + "eval_builtin_args(\{source}, al, vl) → \{guards}\{kept("globals_of_builtin_args(al)")} → (\{list_out("al", "vl")})",
    seq([
      @tactics.repeat_tac(g => {
        let (binder, _) = @basics.dest_forall(g.1)
        guard binder != tm(source_args) else { raise Failure("ready for argument list induction") }
        @tactics.gen_tac(g)
      }),
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        seq([
          gens, rw([ea, thm("list_forall2_nil_l")]), strip, subst_vars(),
          @tactics.exists_tac(tm("(NIL : List[Val])")),
          rw([@bool.conjunct1(f2), @bool.conjunct1(val_list)]),
        ]),
        seq([
          gens, @tactics.disch_then(h => {
            let split = @simp.rewrite_rule(@list.List([ea, thm("list_forall2_cons_l")]))(h)
            @tactics.x_choose_then(tm(head_v))(@tactics.x_choose_then(tm(tail_v))(facts => {
              let (eq, rest) = @bool.conj_pair(facts)
              let (first, rest_eval) = @bool.conj_pair(rest)
              seq([
                rw([eq, refs_list, app]), strip,
                @tactics.thenl(@tactics.subgoal_then(tm(
                  "∃ hv : Val, eval_builtin_arg(\{target}, \{head}, hv) && val_inject(j, \{head_v}, hv)",
                ), first_result => @tactics.x_choose_then(tm("(hv : Val)"))(hfirst =>
                  @tactics.thenl(@tactics.subgoal_then(tm(list_out(tail, tail_v)), later =>
                    @tactics.x_choose_then(tm("(tv : List[Val])"))(htail => seq([
                      @tactics.exists_tac(tm("CONS((hv : Val), (tv : List[Val]))")),
                      rw([ea, thm("val_inject_list_cons")]),
                      meson([@bool.conjunct2(f2), hfirst, @simp.rewrite_rule(@list.List([ea]))(htail)]),
                    ]))(later)
                  ), @list.List([
                    @tactics.first_assum(ih => seq([
                      @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([merge]))(@bool.spec(tm(tail_v), ih))),
                      meson([@simp.rewrite_rule(@list.List([@equal.gsym(ea)]))(rest_eval)]),
                    ])),
                  ]))
                )(first_result)), @list.List([
                  seq([
                    @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([merge]))(lemma_arg)),
                    meson([first]),
                  ]),
                ])),
              ])
            }))(split)
          }),
        ]),
      ])),
    ]),
  )
}

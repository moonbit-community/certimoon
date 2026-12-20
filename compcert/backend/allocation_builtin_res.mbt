// CompCert v3.18, backend/Allocproof.v, parallel_set_builtin_res_satisf.
// See allocation.mbt for the license. Both accepted nonempty builtin
// results are register pairs in the sense of AST.rpair. Use the same
// parallel assignment theorem as the ordinary result checker.

///|
fn prove_allocation_builtin_res() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let opt = [@ind_types.injectivity("option"), @ind_types.distinctness("option")]
  let ok = @tactics.prove(@common.tm((
    #|∀ b : Bool, ∀ x : A, ∀ y : A, ((if b { NONE } else { SOME(x) }) == SOME(y)) == (!b && x == y)
  )), seq([gens, @class.cond_cases_tac, rw(opt)]))
  let ordinary = (pair : String) => {
    let args = ["(rs : \{rtlgen_rs})", "(ls : Ltl_locset)", "(r : Positive)", pair]
    let rule = @bool.ispecl(@list.List(args.map(@common.tm)), thm("allocation_parallel_assignment_satisf_2"))
    @bool.gen_all(@simp.rewrite_rule(@list.List([
      thm("allocation_remove_equations_res"), ok, thm("locmap_setpair"), thm("regs_of_rpair"),
      @lists.thm("MAP"), @lists.thm("ALL"),
    ] + opt))(rule))
  }
  let one = ordinary("One((m : Mreg))")
  let two = ordinary("Twolong((hi : Mreg), (lo : Mreg))")
  let reduce = rw([
    thm("allocation_remove_equations_builtin_res"), thm("params_of_builtin_res"),
    thm("regmap_setres"), thm("locmap_setres"), @lists.thm("ALL"), @lists.thm("APPEND"),
  ] + opt)
  let parts = seq([
    cases_on("a0", "Builtin_res[Mreg]", "builtin_res"),
    cases_on("a1", "Builtin_res[Mreg]", "builtin_res"), reduce,
    @class.cond_cases_tac, rw(opt), op_meson([two]),
  ])
  lemma("allocation_parallel_set_builtin_res_satisf", (
    $|∀ env : \{cmty_te}, ∀ res : Builtin_res[Positive], ∀ res' : Builtin_res[Mreg],
    $|∀ e : Allocation_eqs, ∀ e' : Allocation_eqs, ∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, ∀ v : Val, ∀ v' : Val,
    #|allocation_remove_equations_builtin_res(env, res, res', e) == SOME(e') →
    #|  ALL((r : Positive) => allocation_reg_unconstrained(r, e'), params_of_builtin_res(res)) →
    #|  ALL((mr : Mreg) => allocation_loc_unconstrained(R(mr), e'), params_of_builtin_res(res')) →
    #|  allocation_satisf(rs, ls, e') → val_lessdef(v, v') →
    #|  allocation_satisf(regmap_setres(res, v, rs), locmap_setres(res', v', ls), e)
  ), seq([
    gens, @tactics.thenl(cases_on("res", "Builtin_res[Positive]", "builtin_res"), @list.List([
      @tactics.thenl(cases_on("res'", "Builtin_res[Mreg]", "builtin_res"), @list.List([
        seq([reduce, op_meson([one])]), reduce, parts,
      ])),
      seq([cases_on("res'", "Builtin_res[Mreg]", "builtin_res"), reduce, op_meson([])]),
      seq([cases_on("res'", "Builtin_res[Mreg]", "builtin_res"), reduce]),
    ])),
  ]))
}

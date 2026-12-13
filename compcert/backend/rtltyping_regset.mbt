// CompCert v3.18, backend/RTLtyping.v, type preservation for register
// updates and instruction results. See rtltyping.mbt for the license.

///|
fn define_rtltyping_regset() -> Unit raise {
  def("rtltyping_wt_regset", (
    $|∀ env : \{cmty_te}, ∀ rs : \{rtlgen_rs}, rtltyping_wt_regset(env, rs) ==
    #|  (∀ r : Positive, val_has_type(pmap_get(r, rs), env(r)))
  ))
}

///|
fn prove_rtltyping_regset() -> Unit raise {
  let env = "∀ env : \{cmty_te}, "
  let rs = "∀ rs : \{rtlgen_rs}, "
  let regs = thm("rtltyping_wt_regset")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let map = @lists.thm("MAP")
  let types = thm("val_has_type_list")
  lemma("rtltyping_wt_regset_assign", env + rs + (
    #|∀ v : Val, ∀ r : Positive, rtltyping_wt_regset(env, rs) →
    #|  val_has_type(v, env(r)) → rtltyping_wt_regset(env, pmap_set(r, v, rs))
  ), seq([rw([regs, thm("pmap_gsspec")]), strip, @class.cond_cases_tac, op_meson([])]))
  let assign = thm("rtltyping_wt_regset_assign")
  lemma("rtltyping_wt_regset_list", env + rs + (
    #|rtltyping_wt_regset(env, rs) → (∀ rl : List[Positive],
    #|  val_has_type_list(MAP((r : Positive) => pmap_get(r, rs), rl), MAP(env, rl)))
  ), seq([
    rw([regs]), gens, @tactics.disch_tac, @lists.list_induct_tac,
    @simp.asm_rewrite_tac(@list.List([map, types])),
  ]))
  lemma("rtltyping_wt_regset_setres", env + rs + (
    #|∀ v : Val, ∀ res : Builtin_res[Positive], rtltyping_wt_regset(env, rs) →
    #|  val_has_type(v, rtltyping_type_of_builtin_res(env, res)) →
    #|  rtltyping_wt_regset(env, regmap_setres(res, v, rs))
  ), seq([
    gens, cases_on("res", "Builtin_res[Positive]", "builtin_res"),
    rw([thm("regmap_setres"), thm("rtltyping_type_of_builtin_res")]), op_meson([assign]),
  ]))
  let empty = @tactics.prove(@common.tm(env + "rtltyping_wt_regset(env, pmap_init(Vundef))"),
    rw([regs, thm("pmap_gi"), thm("val_has_type")]))
  lemma("rtltyping_wt_init_regs", env + (
    #|∀ rl : List[Positive], ∀ args : List[Val],
    #|val_has_type_list(args, MAP(env, rl)) → rtltyping_wt_regset(env, rtl_init_regs(args, rl))
  ), seq([
    @tactics.gen_tac, @lists.list_induct_tac, gens, cases_on("args", "List[Val]", "list"),
    rw([thm("rtl_init_regs"), empty, map, types]), op_meson([assign]),
  ]))
  let ctx = env + "∀ f : Rtl_function, "
  let wt = thm("rtltyping_wt_instr")
  // Omove returns its single argument. All other operations have a
  // result type determined by type_of_operation.
  let move_case = seq([
    @tactics.strip_tac, subst_vars(), rw([map, thm("eval_operation"),
      thm("eval_operation_with_symbols"), @ind_types.injectivity("option")]),
    op_meson([assign, regs]),
  ])
  lemma("rtltyping_wt_exec_iop", "∀ ge : Genv[Fundef[Rtl_function], Unit], " + ctx + (
    #|∀ sp : Val, ∀ op : Operation, ∀ args : List[Positive], ∀ res : Positive, ∀ s : Positive,
    $|∀ rs : \{rtlgen_rs}, ∀ m : Mem, ∀ v : Val,
    #|rtltyping_wt_instr(f, env, Iop(op, args, res, s)) →
    #|  eval_operation(ge, sp, op, MAP((r : Positive) => pmap_get(r, rs), args), m) == SOME(v) →
    #|  rtltyping_wt_regset(env, rs) → rtltyping_wt_regset(env, pmap_set(res, v, rs))
  ), seq([
    gens, rw([wt]),
    @tactics.thenl(@class.cond_cases_tac, @list.List([
      move_case, op_meson([assign, thm("type_of_operation_sound")]),
    ])),
  ]))
  lemma("rtltyping_wt_exec_iload", ctx + (
    #|∀ chunk : Memory_chunk, ∀ addr : Addressing, ∀ args : List[Positive], ∀ dst : Positive,
    $|∀ s : Positive, ∀ m : Mem, ∀ a : Val, ∀ v : Val, ∀ rs : \{rtlgen_rs},
    #|rtltyping_wt_instr(f, env, Iload(chunk, addr, args, dst, s)) →
    #|  mem_loadv(chunk, m, a) == SOME(v) →
    #|  rtltyping_wt_regset(env, rs) → rtltyping_wt_regset(env, pmap_set(dst, v, rs))
  ), seq([rw([wt]), op_meson([assign, cmty_load_type()])]))
  lemma("rtltyping_wt_exec_ibuiltin", ctx + (
    #|∀ ef : External_function, ∀ ge : Senv, ∀ args : List[Builtin_arg[Positive]],
    #|∀ res : Builtin_res[Positive], ∀ s : Positive, ∀ vargs : List[Val], ∀ m : Mem,
    $|∀ t : List[Event], ∀ vres : Val, ∀ m' : Mem, ∀ rs : \{rtlgen_rs},
    #|rtltyping_wt_instr(f, env, Ibuiltin(ef, args, res, s)) →
    #|  external_call(ef, ge, vargs, m, t, vres, m') →
    #|  rtltyping_wt_regset(env, rs) → rtltyping_wt_regset(env, regmap_setres(res, vres, rs))
  ), seq([rw([wt]), op_meson([thm("rtltyping_wt_regset_setres"), thm("external_call_well_typed")])]))
  lemma("rtltyping_wt_instr_at", "∀ f : Rtl_function, " + env + (
    #|∀ pc : Positive, ∀ i : Rtl_instruction, rtltyping_wt_function(f, env) →
    #|  ptree_get(pc, rtl_fn_code(f)) == SOME(i) → rtltyping_wt_instr(f, env, i)
  ), seq([rw([thm("rtltyping_wt_function")]), op_meson([])]))
}

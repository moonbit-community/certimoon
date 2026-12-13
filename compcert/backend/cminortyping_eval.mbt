// Cminortyping.v, semantic soundness of expression evaluation.
// See cminortyping.mbt for the license.

///|
fn prove_cminortyping_operations() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let some = @ind_types.injectivity("option")
  let none = @ind_types.distinctness("option")
  let scalar = op_scalar_typing()
  let snd = @pair.thm("SND")
  lemma("cminortyping_type_constant_sound", (
    #|∀ ge : Cminor_genv, ∀ sp : Val, ∀ cst : Cminor_constant, ∀ v : Val,
    #|cminor_eval_constant(ge, sp, cst) == SOME(v) → val_has_type(v, cminortyping_type_constant(cst))
  ), seq([gens, cases_on("cst", "Cminor_constant", "cminor_constant"),
    rw([thm("cminor_eval_constant"), thm("cminortyping_type_constant"), some]), scalar]))
  lemma("cminortyping_type_unop_sound", (
    #|∀ op : Cminor_unary_operation, ∀ v1 : Val, ∀ v : Val,
    #|cminor_eval_unop(op, v1) == SOME(v) → val_has_type(v, SND(cminortyping_type_unop(op)))
  ), seq([gens, cases_on("op", "Cminor_unary_operation", "cminor_unary_operation"),
    rw([thm("cminor_eval_unop"), thm("cminortyping_type_unop"), snd, some]), scalar]))
  // Long comparisons are partial. Successful comparison results are
  // integer booleans regardless of which pointers were comparable.
  let comparison = @tactics.prove(@common.tm((
    #|∀ ob : Option[Bool], ∀ v : Val,
    #|option_map(val_of_bool, ob) == SOME(v) → val_has_type(v, Tint)
  )), seq([
    gens, cases_on("ob", "Option[Bool]", "option"), rw([thm("option_map"), none, some]),
    @tactics.disch_tac, subst_vars(), rw([thm("val_of_bool")]), @class.cond_cases_tac,
    rw([thm("vtrue"), thm("vfalse"), thm("val_has_type")]),
  ]))
  lemma("cminortyping_type_binop_sound", (
    #|∀ op : Cminor_binary_operation, ∀ v1 : Val, ∀ v2 : Val, ∀ m : Mem, ∀ v : Val,
    #|cminor_eval_binop(op, v1, v2, m) == SOME(v) → val_has_type(v, SND(cminortyping_type_binop(op)))
  ), seq([
    gens, cases_on("op", "Cminor_binary_operation", "cminor_binary_operation"),
    rw([thm("cminor_eval_binop"), thm("cminortyping_type_binop"), snd, some,
      thm("val_cmp"), thm("val_cmpu"), thm("val_cmpf"), thm("val_cmpfs"),
      thm("val_cmpl"), thm("val_cmplu"), comparison]), scalar,
  ]))
}

///|
fn cmty_load_type() -> @kernel.Thm raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  @tactics.prove(@common.tm((
    #|∀ chunk : Memory_chunk, ∀ m : Mem, ∀ addr : Val, ∀ v : Val,
    #|mem_loadv(chunk, m, addr) == SOME(v) → val_has_type(v, type_of_chunk(chunk))
  )), seq([gens, cases_on("addr", "Val", "val"), rw([thm("mem_loadv"), @ind_types.distinctness("option")]),
    @class.cond_cases_tac, op_meson([thm("mem_load_type"), @ind_types.distinctness("option")])]))
}

///|
fn prove_cminortyping_eval() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let load_type = cmty_load_type()
  let ctx = "∀ env : \{cmty_te}, ∀ ge : Cminor_genv, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, "
  let wt = thm("cminortyping_wt_expr")
  let cases = [
    thm("cminortyping_wt_env"), thm("cminortyping_type_constant_sound"),
    thm("cminortyping_type_unop_sound"), thm("cminortyping_type_binop_sound"), load_type,
  ]
  lemma("cminortyping_wt_eval_expr", ctx + (
    #|∀ a : Cminor_expr, ∀ v : Val, cminor_eval_expr(ge, sp, e, m, a, v) →
    #|  (∀ t : Typ, cminortyping_wt_expr(env, a, t) → cminortyping_wt_env(env, e) → val_has_type(v, t))
  ), seq([
    @tactics.gen_tac, @tactics.match_mp_tac(thm("cminor_eval_expr_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac),
      @list.List(cases.map(rule => seq([rw([wt]), strip, subst_vars(), op_meson([rule])])))),
  ]))
  lemma("cminortyping_wt_eval_exprlist", ctx + (
    #|∀ al : List[Cminor_expr], ∀ vl : List[Val], cminor_eval_exprlist(ge, sp, e, m, al, vl) →
    #|  (∀ tl : List[Typ], list_forall2(cminortyping_wt_expr(env), al, tl) →
    #|    cminortyping_wt_env(env, e) → val_has_type_list(vl, tl))
  ), seq([
    @tactics.gen_tac, @tactics.match_mp_tac(thm("cminor_eval_exprlist_induct")),
    @tactics.conj_tac, rw([thm("list_forall2_nil_l"), thm("list_forall2_cons_l")]),
    strip, subst_vars(), rw([thm("val_has_type_list")]), op_meson([thm("cminortyping_wt_eval_expr")]),
  ]))
}

///|
fn prove_cminortyping_lookup() -> Unit raise {
  let ctx = "∀ p : Cminor_program, cminortyping_wt_program(p) → "
  let pred = @common.tm((
    #|(ge : Cminor_genv) => (∀ b : Positive, ∀ fd : Cminor_fundef,
    #|  genv_find_def(ge, b) == SOME(Gfun(fd)) → cminortyping_wt_fundef(fd))
  ))
  let preserve = @simp.rewrite_rule(@list.List([]))(@bool.ispec(pred,
    @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(thm("genv_add_globals_preserves"))))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma("cminortyping_wt_find_funct_ptr", ctx + (
    #|(∀ b : Positive, ∀ fd : Cminor_fundef,
    #|  genv_find_funct_ptr(genv_globalenv(p), b) == SOME(fd) → cminortyping_wt_fundef(fd))
  ), seq([
    @tactics.gen_tac, rw([thm("cminortyping_wt_program"), thm("genv_find_funct_ptr_iff"), thm("genv_globalenv")]),
    @tactics.disch_tac, @tactics.match_mp_tac(preserve),
    rw([thm("genv_find_def"), thm("genv_add_global_fields"), thm("genv_empty_genv_fields"),
      thm("ptree_gsspec"), @pair.thm("SND"), thm("ptree_gempty"), @ind_types.distinctness("option")]),
    gens, @tactics.strip_tac, gens, @class.cond_cases_tac,
    rw([@ind_types.injectivity("option")]), op_meson([]),
  ]))
  lemma("cminortyping_wt_find_funct", ctx + (
    #|(∀ v : Val, ∀ fd : Cminor_fundef,
    #|  genv_find_funct(genv_globalenv(p), v) == SOME(fd) → cminortyping_wt_fundef(fd))
  ), seq([
    @tactics.gen_tac, @tactics.disch_tac, gens, @tactics.disch_then(h =>
      @tactics.choose_then(eq => seq([
        @tactics.mp_tac(h), rw([eq, thm("genv_find_funct_find_funct_ptr")]),
        op_meson([thm("cminortyping_wt_find_funct_ptr")]),
      ]))(@drule.match_mp(thm("genv_find_funct_inv"))(h))),
  ]))
}

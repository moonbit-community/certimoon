// Cminortyping.v, well-typed environments, continuations and states.
// See cminortyping.mbt for the license. A call continuation uses the
// caller's assignment for the saved environment and the callee's
// return type for the destination.

///|
fn define_cminortyping_states() -> Unit raise {
  let te = cmty_te
  def("cminortyping_wt_env", (
    $|∀ env : \{te}, ∀ e : Cminor_env, cminortyping_wt_env(env, e) ==
    #|  (∀ id : Positive, ∀ v : Val, ptree_get(id, e) == SOME(v) → val_has_type(v, env(id)))
  ))
  def("cminortyping_def_env", (
    #|∀ f : Cminor_function, ∀ e : Cminor_env, cminortyping_def_env(f, e) ==
    #|  (∀ id : Positive, MEM(id, cminor_fn_params(f)) || MEM(id, cminor_fn_vars(f)) →
    #|    (∃ v : Val, ptree_get(id, e) == SOME(v)))
  ))
  let saved = (
    $|(∃ caller : \{te}, cminortyping_wt_function(caller, f) &&
    #|  cminortyping_wt_cont(caller, sig_res(cminor_fn_sig(f)), k) &&
    #|  cminortyping_wt_env(caller, e) && cminortyping_def_env(f, e) &&
    #|  cminortyping_wt_opt_assign(caller, dst, ret))
  )
  rec_def("cminortyping_wt_cont", thm("cminor_cont_recursion"), (
    $|(cminortyping_wt_cont : (\{te}, Xtype, Cminor_cont) -> Bool)(env, ret, Cminor_Kstop) == (ret == Xint) &&
    #|cminortyping_wt_cont(env, ret, Cminor_Kseq(s, k)) ==
    #|  (cminortyping_wt_stmt(env, ret, s) && cminortyping_wt_cont(env, ret, k)) &&
    #|cminortyping_wt_cont(env, ret, Cminor_Kblock(k)) == cminortyping_wt_cont(env, ret, k) &&
    $|cminortyping_wt_cont(env, ret, Cminor_Kcall(dst, f, sp, e, k)) == \{saved}
  ))
  def("cminortyping_wt_cont_call", (
    #|(cminortyping_wt_cont_call : (Cminor_cont, Xtype) -> Bool)(Cminor_Kstop, ret) == (ret == Xint) &&
    #|cminortyping_wt_cont_call(Cminor_Kseq(s, k), ret) == F &&
    #|cminortyping_wt_cont_call(Cminor_Kblock(k), ret) == F &&
    $|cminortyping_wt_cont_call(Cminor_Kcall(dst, f, sp, e, k), ret) == \{saved}
  ))
  def("cminortyping_wt_state", (
    #|(cminortyping_wt_state : (Cminor_state) -> Bool)(Cminor_State(f, s, k, sp, e, m)) ==
    $|  (∃ env : \{te}, cminortyping_wt_function(env, f) &&
    #|    cminortyping_wt_stmt(env, sig_res(cminor_fn_sig(f)), s) &&
    #|    cminortyping_wt_cont(env, sig_res(cminor_fn_sig(f)), k) &&
    #|    cminortyping_wt_env(env, e) && cminortyping_def_env(f, e)) &&
    #|cminortyping_wt_state(Cminor_Callstate(fd, args, k, m)) ==
    #|  (cminortyping_wt_fundef(fd) && val_has_type_list(args, proj_sig_args(cminor_funsig(fd))) &&
    #|   cminortyping_wt_cont_call(k, sig_res(cminor_funsig(fd)))) &&
    #|cminortyping_wt_state(Cminor_Returnstate(v, k, m)) ==
    #|  (∃ ret : Xtype, val_has_type(v, proj_xtype(ret)) && cminortyping_wt_cont_call(k, ret))
  ))
}

///|
fn prove_cminortyping_cont() -> Unit raise {
  let ctx = "∀ env : \{cmty_te}, ∀ ret : Xtype, "
  let rules = [thm("cminortyping_wt_cont"), thm("cminortyping_wt_cont_call"),
    thm("cminor_is_call_cont"), thm("cminor_call_cont")]
  let cases = seq([@tactics.repeat_tac(@tactics.gen_tac), cases_on("k", "Cminor_cont", "cminor_cont"), rw(rules)])
  lemma("cminortyping_wt_is_call_cont", ctx + (
    #|∀ k : Cminor_cont, cminortyping_wt_cont(env, ret, k) → cminor_is_call_cont(k) → cminortyping_wt_cont_call(k, ret)
  ), cases)
  lemma("cminortyping_wt_cont_other", ctx + (
    #|∀ k : Cminor_cont, cminortyping_wt_cont_call(k, ret) → cminortyping_wt_cont(env, ret, k)
  ), cases)
  lemma("cminortyping_call_cont_wt", ctx + (
    #|∀ k : Cminor_cont, cminortyping_wt_cont(env, ret, k) → cminortyping_wt_cont_call(cminor_call_cont(k), ret)
  ), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.match_mp_tac(thm("cminor_cont_induct")),
    rw(rules), op_meson([]),
  ]))
}

///|
fn prove_cminortyping_env() -> Unit raise {
  let te = "∀ env : \{cmty_te}, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let store = thm("ptree_gsspec")
  let some = @ind_types.injectivity("option")
  let wt = thm("cminortyping_wt_env")
  let defined = thm("cminortyping_def_env")
  lemma("cminortyping_wt_env_assign", te + (
    #|∀ id : Positive, ∀ e : Cminor_env, ∀ v : Val, cminortyping_wt_env(env, e) →
    #|  val_has_type(v, env(id)) → cminortyping_wt_env(env, ptree_set(id, v, e))
  ), seq([
    rw([wt, store]), gens, @tactics.disch_tac, @tactics.disch_tac, gens,
    @class.cond_cases_tac, rw([some]), op_meson([]),
  ]))
  lemma("cminortyping_def_env_assign", (
    #|∀ f : Cminor_function, ∀ e : Cminor_env, ∀ id : Positive, ∀ v : Val,
    #|cminortyping_def_env(f, e) → cminortyping_def_env(f, ptree_set(id, v, e))
  ), seq([
    rw([defined, store]), @tactics.repeat_tac(@tactics.strip_tac),
    @class.cond_cases_tac, op_meson([]),
  ]))
  let params = thm("cminor_set_params")
  let mem = @lists.thm("MEM")
  let lists = seq([@tactics.gen_tac, @lists.list_induct_tac, gens, cases_on("vl", "List[Val]", "list")])
  let empty = @tactics.prove(@common.tm(te + "cminortyping_wt_env(env, ptree_empty)"),
    rw([wt, thm("ptree_gempty"), @ind_types.distinctness("option")]))
  lemma("cminortyping_wt_env_set_params", te + (
    #|∀ il : List[Positive], ∀ vl : List[Val],
    #|val_has_type_list(vl, MAP(env, il)) → cminortyping_wt_env(env, cminor_set_params(vl, il))
  ), seq([lists, rw([params, empty, @lists.thm("MAP"), thm("val_has_type_list")]),
    op_meson([thm("cminortyping_wt_env_assign")])]))
  lemma("cminortyping_def_set_params", (
    #|∀ id : Positive, ∀ il : List[Positive], ∀ vl : List[Val], MEM(id, il) →
    #|  (∃ v : Val, ptree_get(id, cminor_set_params(vl, il)) == SOME(v))
  ), seq([lists, rw([mem, params, store]), @class.cond_cases_tac, op_meson([])]))
  let locals = thm("cminor_set_locals")
  let undef = @tactics.prove(@common.tm("∀ t : Typ, val_has_type(Vundef, t)"), rw([thm("val_has_type")]))
  lemma("cminortyping_wt_env_set_locals", te + (
    #|∀ il : List[Positive], ∀ e : Cminor_env,
    #|cminortyping_wt_env(env, e) → cminortyping_wt_env(env, cminor_set_locals(il, e))
  ), seq([@tactics.gen_tac, @lists.list_induct_tac, rw([locals]),
    op_meson([thm("cminortyping_wt_env_assign"), undef])]))
  lemma("cminortyping_def_set_locals", (
    #|∀ id : Positive, ∀ il : List[Positive], ∀ e : Cminor_env,
    #|(∃ v : Val, ptree_get(id, e) == SOME(v)) || MEM(id, il) →
    #|  (∃ v : Val, ptree_get(id, cminor_set_locals(il, e)) == SOME(v))
  ), seq([@tactics.gen_tac, @lists.list_induct_tac, gens, rw([mem, locals, store]),
    @class.cond_cases_tac, op_meson([])]))
}

///|
/// State the successful branch of find_label's option match explicitly.
fn prove_cminortyping_find_label() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let found = @tactics.prove(@common.tm((
    #|∀ x : Option[A], ∀ y : Option[A], ∀ z : A,
    #|((match x { SOME(p) => SOME(p); NONE => y }) == SOME(z)) ==
    #|  (x == SOME(z) || (x == NONE && y == SOME(z)))
  )), seq([gens, cases_on("x", "Option[A]", "option"), rw([@ind_types.distinctness("option")])]))
  let cont = thm("cminortyping_wt_cont")
  let stmt = thm("cminortyping_wt_stmt")
  lemma("cminortyping_wt_find_label", (
    $|∀ env : \{cmty_te}, ∀ ret : Xtype, ∀ lbl : Positive, ∀ s : Cminor_stmt, ∀ k : Cminor_cont,
    #|cminortyping_wt_stmt(env, ret, s) → cminortyping_wt_cont(env, ret, k) →
    #|  (∀ s' : Cminor_stmt, ∀ k' : Cminor_cont,
    #|    cminor_find_label(lbl, s, k) == SOME((s', k')) →
    #|      cminortyping_wt_stmt(env, ret, s') && cminortyping_wt_cont(env, ret, k'))
  ), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.match_mp_tac(thm("cminor_stmt_induct")),
    rw([thm("cminor_find_label"), found, stmt, @ind_types.distinctness("option")]),
    @tactics.repeat_tac(@tactics.conj_tac), gens, @tactics.strip_tac, gens,
    @tactics.try_tac(@class.cond_cases_tac), rw([@ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]),
    op_meson([@bool.conjuncts_rule(cont).to_array()[1], @bool.conjuncts_rule(cont).to_array()[2],
      @bool.conjuncts_rule(stmt).to_array()[8]]),
  ]))
}

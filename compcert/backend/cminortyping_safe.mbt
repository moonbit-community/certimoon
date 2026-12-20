// Cminortyping.v, safe expressions. See cminortyping.mbt for the license.
// PSet already implements membership in a PTree of unit.

///|
let cmty_add_id : String = "(ki : Ptree_tree[Unit]) => (id : Positive) => pset_add(id, ki)"

///|
fn define_cminortyping_safe() -> Unit raise {
  let add = cmty_add_id
  def("cminortyping_is_known", (
    #|∀ ki : Ptree_tree[Unit], ∀ id : Positive, cminortyping_is_known(ki, id) == pset_in(id, ki)
  ))
  def("cminortyping_known_id", (
    #|∀ f : Cminor_function, cminortyping_known_id(f) ==
    $|  fold_left(\{add}, cminor_fn_vars(f), fold_left(\{add}, cminor_fn_params(f), pset_empty))
  ))
  def("cminortyping_safe_unop", (
    #|∀ op : Cminor_unary_operation, cminortyping_safe_unop(op) == (match op {
    #|  Cminor_Ointoffloat => F; Cminor_Ointuoffloat => F; Cminor_Ofloatofint => F; Cminor_Ofloatofintu => F;
    #|  Cminor_Ointofsingle => F; Cminor_Ointuofsingle => F; Cminor_Osingleofint => F; Cminor_Osingleofintu => F;
    #|  Cminor_Olongoffloat => F; Cminor_Olonguoffloat => F; Cminor_Ofloatoflong => F; Cminor_Ofloatoflongu => F;
    #|  Cminor_Olongofsingle => F; Cminor_Olonguofsingle => F; Cminor_Osingleoflong => F; Cminor_Osingleoflongu => F;
    #|  other => T
    #|})
  ))
  def("cminortyping_safe_binop", (
    #|∀ op : Cminor_binary_operation, cminortyping_safe_binop(op) == (match op {
    #|  Cminor_Odiv => F; Cminor_Odivu => F; Cminor_Omod => F; Cminor_Omodu => F;
    #|  Cminor_Odivl => F; Cminor_Odivlu => F; Cminor_Omodl => F; Cminor_Omodlu => F;
    #|  Cminor_Ocmpl(c) => F; Cminor_Ocmplu(c) => F;
    #|  other => T
    #|})
  ))
  rec_def("cminortyping_safe_expr", thm("cminor_expr_recursion"), (
    #|(cminortyping_safe_expr : (Ptree_tree[Unit], Cminor_expr) -> Bool)(ki, Cminor_Evar(id)) == cminortyping_is_known(ki, id) &&
    #|cminortyping_safe_expr(ki, Cminor_Econst(c)) == T &&
    #|cminortyping_safe_expr(ki, Cminor_Eunop(uop, a)) ==
    #|  (cminortyping_safe_unop(uop) && cminortyping_safe_expr(ki, a)) &&
    #|cminortyping_safe_expr(ki, Cminor_Ebinop(bop, a, b)) ==
    #|  (cminortyping_safe_binop(bop) && cminortyping_safe_expr(ki, a) && cminortyping_safe_expr(ki, b)) &&
    #|cminortyping_safe_expr(ki, Cminor_Eload(chunk, a)) == F
  ))
}

///|
fn prove_cminortyping_known_id() -> Unit raise {
  let add = cmty_add_id
  let fold = @tactics.prove(@common.tm((
    #|∀ l : List[Positive], ∀ ki : Ptree_tree[Unit], ∀ x : Positive,
    $|pset_in(x, fold_left(\{add}, l, ki)) == (MEM(x, l) || pset_in(x, ki))
  )), seq([@lists.list_induct_tac,
    @simp.asm_rewrite_tac(@list.List([thm("fold_left"), @lists.thm("MEM"), thm("pset_add_iff")])), op_meson([])]))
  let ctx = "∀ f : Cminor_function, ∀ id : Positive, "
  let known = "cminortyping_is_known(cminortyping_known_id(f), id)"
  let declared = "MEM(id, cminor_fn_params(f)) || MEM(id, cminor_fn_vars(f))"
  lemma("cminortyping_known_id_iff", ctx + "\{known} == (\{declared})",
    seq([rw([thm("cminortyping_is_known"), thm("cminortyping_known_id"), fold, thm("pset_empty_1")]), op_meson([])]))
  let iff = thm("cminortyping_known_id_iff")
  lemma("cminortyping_known_id_sound_1", ctx +
    "∀ x : Unit, ptree_get(id, cminortyping_known_id(f)) == SOME(x) → \{declared}",
    seq([rw([@equal.gsym(iff), thm("cminortyping_is_known"), thm("pset_in"), thm("pset_mem")]),
      op_meson([@ind_types.distinctness("option")])]))
  lemma("cminortyping_known_id_sound_2", ctx + "\{known} → \{declared}", rw([iff]))
}

///|
fn prove_cminortyping_eval_safe() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let some = @ind_types.injectivity("option")
  let constant = @tactics.prove(@common.tm((
    #|∀ ge : Cminor_genv, ∀ sp : Val, ∀ c : Cminor_constant,
    #|∃ v : Val, cminor_eval_constant(ge, sp, c) == SOME(v)
  )), seq([gens, cases_on("c", "Cminor_constant", "cminor_constant"),
    rw([thm("cminor_eval_constant"), some]), op_meson([])]))
  let unary = @tactics.prove(@common.tm((
    #|∀ op : Cminor_unary_operation, ∀ x : Val, cminortyping_safe_unop(op) →
    #|  (∃ v : Val, cminor_eval_unop(op, x) == SOME(v))
  )), seq([gens, cases_on("op", "Cminor_unary_operation", "cminor_unary_operation"),
    rw([thm("cminortyping_safe_unop"), thm("cminor_eval_unop"), some]), op_meson([])]))
  let binary = @tactics.prove(@common.tm((
    #|∀ op : Cminor_binary_operation, ∀ x : Val, ∀ y : Val, ∀ m : Mem, cminortyping_safe_binop(op) →
    #|  (∃ v : Val, cminor_eval_binop(op, x, y, m) == SOME(v))
  )), seq([gens, cases_on("op", "Cminor_binary_operation", "cminor_binary_operation"),
    rw([thm("cminortyping_safe_binop"), thm("cminor_eval_binop"), some]), op_meson([])]))
  let rules = @bool.conjuncts_rule(thm("cminor_eval_expr_rules")).to_array()
  let base = seq([rw([thm("cminortyping_safe_expr")]), @tactics.repeat_tac(@tactics.strip_tac)])
  lemma("cminortyping_eval_safe_expr", (
    #|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ a : Cminor_expr,
    #|cminortyping_def_env(f, e) → cminortyping_safe_expr(cminortyping_known_id(f), a) →
    #|  (∃ v : Val, cminor_eval_expr(ge, sp, e, m, a, v))
  ), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
    @tactics.match_mp_tac(thm("cminor_expr_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
      seq([base, op_meson([rules[0], thm("cminortyping_def_env"), thm("cminortyping_known_id_sound_2")])]),
      seq([base, op_meson([rules[1], constant])]),
      seq([base, op_meson([rules[2], unary])]),
      seq([base, op_meson([rules[3], binary])]),
      base,
    ])),
  ]))
}

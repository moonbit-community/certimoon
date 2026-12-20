// SelectOp.vp and SelectOpproof.v, builtin arguments. See selectop.mbt.
// On RV64 only Oaddlimm can be folded into BA_addptr.

///|
fn define_selectop_builtin_arg() -> Unit raise {
  def("selectop_builtin_arg", (
    #|∀ a : Cminorsel_expr, selectop_builtin_arg(a) == (match a {
    #|  CminorSel_Eop(Ointconst(n), CminorSel_Enil) => BA_int(n);
    #|  CminorSel_Eop(Oaddrsymbol(id, ofs), CminorSel_Enil) => BA_addrglobal(id, ofs);
    #|  CminorSel_Eop(Oaddrstack(ofs), CminorSel_Enil) => BA_addrstack(ofs);
    #|  CminorSel_Eop(Omakelong, CminorSel_Econs(CminorSel_Eop(Ointconst(h), CminorSel_Enil),
    #|    CminorSel_Econs(CminorSel_Eop(Ointconst(l), CminorSel_Enil), CminorSel_Enil))) => BA_long(int64_ofwords(h, l));
    #|  CminorSel_Eop(Omakelong, CminorSel_Econs(hi, CminorSel_Econs(lo, CminorSel_Enil))) => BA_splitlong(BA(hi), BA(lo));
    #|  CminorSel_Eload(chunk, Ainstack(ofs), CminorSel_Enil) => BA_loadstack(chunk, ofs);
    #|  CminorSel_Eop(Oaddlimm(n), CminorSel_Econs(t, CminorSel_Enil)) => BA_addptr(BA(t), BA_long(n));
    #|  other => BA(a)
    #|})
  ))
}

///|
fn prove_selectop_builtin_arg() -> Unit raise {
  let rules = @bool.conjuncts_rule(thm("cminorsel_eval_builtin_arg_rules")).to_array()
  let direct = (rule : Int) => seq([
    rw(selectop_eval_rules()), @tactics.strip_tac, subst_vars(),
    if rule == 2 { rw([thm("val_longofwords")]) } else { @tactics.all_tac },
    op_meson([rules[rule]]),
  ])
  let load = seq([
    rw([thm("selectop_eval_load"), thm("selectop_eval_nil")]), @tactics.strip_tac, subst_vars(),
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([
      thm("eval_addressing_Ainstack"), @ind_types.injectivity("option")]))),
    subst_vars(), op_meson([rules[5]]),
  ])
  let add = @simp.rewrite_rule(@list.List([thm("archi_ptr64")]))(rules[10])
  let offset = seq([
    rw(selectop_eval_rules()), @tactics.strip_tac, subst_vars(),
    @tactics.match_mp_tac(add), op_meson([rules[0], rules[2]]),
  ])
  lemma("selectop_eval_builtin_arg", selectop_ctx + (
    #|∀ a : Cminorsel_expr, ∀ v : Val, cminorsel_eval_expr(ge, sp, e, m, NIL, a, v) →
    #|  cminorsel_eval_builtin_arg(ge, sp, e, m, selectop_builtin_arg(a), v)
  ), seq([
    @tactics.repeat_tac(@tactics.gen_tac), rw([thm("selectop_builtin_arg")]),
    selectop_match([direct(1), direct(8), direct(6), direct(2), direct(9), load, offset, op_meson([rules[0]])]),
  ]))
}

// CompCert v3.18, riscV/SelectLong.vp and SelectLongproof.v, by Xavier
// Leroy (INRIA) and Prashanth Mundkur (SRI International). Copyright
// INRIA. Distributed under the INRIA Non-Commercial License Agreement.
// The SRI contributions are adapted under its contributor agreement
// with INRIA. See LICENSE.
//
// The port targets RV64, where longconst uses one native instruction.
// selectlong_direct.mbt covers high products by constants, division and
// remainder primitives and floating-point conversions. selectop_cast.mbt,
// selectop_bitwise.mbt, selectop_shift*.mbt, selectop_add*.mbt,
// selectop_compare*.mbt and selectop_mul*.mbt also cover native long
// operations. selectdiv_integer.mbt defines is_longconst for division
// and remainder. Other constructors match literals inline.

///|
fn define_selectlong_constant() -> Unit raise {
  def("selectlong_longconst",
    "∀ n : Word[64], selectlong_longconst(n) == CminorSel_Eop(Olongconst(n), CminorSel_Enil)")
}

///|
fn prove_selectlong_constant() -> Unit raise {
  let op = @bool.conjuncts_rule(thm("cminorsel_eval_expr_rules")).to_array()[1]
  let nil = @bool.conjunct1(thm("cminorsel_eval_exprlist_rules"))
  lemma("selectlong_eval_longconst", cminorsel_eval_context +
    "∀ n : Word[64], cminorsel_eval_expr(ge, sp, e, m, le, selectlong_longconst(n), Vlong(n))",
    seq([@tactics.repeat_tac(@tactics.gen_tac), rw([thm("selectlong_longconst")]),
      @tactics.match_mp_tac(op), @tactics.exists_tac(@common.tm("(NIL : List[Val])")),
      rw([nil, thm("eval_operation"), thm("eval_operation_with_symbols")])]))
}

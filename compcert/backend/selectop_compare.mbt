// SelectOp.vp and SelectLong.vp, integer comparisons. See selectop.mbt
// and selectlong.mbt. On RV64 the two is_longconst tests are inlined.

///|
fn define_selectop_comparisons() -> Unit raise {
  def("selectop_compimm", (
    #|∀ default : (Comparison, Word[32]) -> Condition, ∀ sem : (Comparison, Word[32], Word[32]) -> Bool,
    #|∀ c : Comparison, ∀ a : Cminorsel_expr, ∀ n : Word[32],
    #|selectop_compimm(default, sem, c, a, n) == (match (c, a) {
    #|  (d, CminorSel_Eop(Ointconst(k), CminorSel_Enil)) =>
    #|    CminorSel_Eop(Ointconst(if sem(d, k, n) { integers_one } else { integers_zero }), CminorSel_Enil);
    #|  (Ceq, CminorSel_Eop(Ocmp(cond), al)) =>
    #|    if n == integers_zero { CminorSel_Eop(Ocmp(negate_condition(cond)), al) }
    #|    else if n == integers_one { CminorSel_Eop(Ocmp(cond), al) }
    #|    else { CminorSel_Eop(Ointconst(integers_zero), CminorSel_Enil) };
    #|  (Cne, CminorSel_Eop(Ocmp(cond), al)) =>
    #|    if n == integers_zero { CminorSel_Eop(Ocmp(cond), al) }
    #|    else if n == integers_one { CminorSel_Eop(Ocmp(negate_condition(cond)), al) }
    #|    else { CminorSel_Eop(Ointconst(integers_one), CminorSel_Enil) };
    #|  other => CminorSel_Eop(Ocmp(default(c, n)), CminorSel_Econs(a, CminorSel_Enil))
    #|})
  ))
  let args = "∀ c : Comparison, ∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr, "
  for u in ["", "u"] {
    let sem = "integers_cmp" + u
    let imm = "selectop_compimm(Ccomp\{u}imm, \{sem}, "
    def("selectop_comp" + u, args + (
      $|selectop_comp\{u}(c, a, b) == (match (a, b) {
      $|  (CminorSel_Eop(Ointconst(n), CminorSel_Enil), t) => \{imm}swap_comparison(c), t, n);
      $|  (t, CminorSel_Eop(Ointconst(n), CminorSel_Enil)) => \{imm}c, t, n);
      $|  other => CminorSel_Eop(Ocmp(Ccomp\{u}(c)), CminorSel_Econs(a, CminorSel_Econs(b, CminorSel_Enil)))
      #|})
    ))
    let left = "CminorSel_Eop(Olongconst(i), CminorSel_Enil)"
    let right = "CminorSel_Eop(Olongconst(j), CminorSel_Enil)"
    def("selectlong_cmpl" + u, args + (
      $|selectlong_cmpl\{u}(c, a, b) == (match (a, b) {
      $|  (\{left}, \{right}) =>
      $|    CminorSel_Eop(Ointconst(if \{sem}(c, i, j) { integers_one } else { integers_zero }), CminorSel_Enil);
      $|  (\{left}, t) => CminorSel_Eop(Ocmp(Ccompl\{u}imm(swap_comparison(c), i)), CminorSel_Econs(t, CminorSel_Enil));
      $|  (t, \{right}) => CminorSel_Eop(Ocmp(Ccompl\{u}imm(c, j)), CminorSel_Econs(t, CminorSel_Enil));
      $|  other => CminorSel_Eop(Ocmp(Ccompl\{u}(c)), CminorSel_Econs(a, CminorSel_Econs(b, CminorSel_Enil)))
      #|})
    ))
  }
}

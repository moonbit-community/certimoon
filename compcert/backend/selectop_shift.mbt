// SelectOp.vp and SelectLong.vp. See selectop.mbt and selectlong.mbt.
// Shift counts are 32-bit words for both widths. A shift with a large
// constant count uses the general opcode. Two nested immediate shifts
// combine only when the sum is in range. These are wrapping word sums.

///|
let selectop_shifts : Array[(String, String, String)] = [
  ("shl", "shll", "SHL"), ("shr", "shrl", "ISHR"), ("shru", "shrlu", "USHR"),
]

///|
fn selectop_shift_ops(long : Bool, narrow : String, wide : String) -> (String, String, String) {
  if long { (wide, "int64_" + narrow + "'", "int64_iwordsize'") } else {
    (narrow, "integers_" + narrow, "integers_iwordsize")
  }
}

///|
fn define_selectop_shifts() -> Unit raise {
  for long in [false, true] {
    let (prefix, suffix, _, _, constant) = selectop_width(long)
    for (narrow, wide, _) in selectop_shifts {
      let (name, shift, bound) = selectop_shift_ops(long, narrow, wide)
      let imm = prefix + name + "imm"
      let normal = "CminorSel_Eop(O\{name}imm(n), CminorSel_Econs(a, CminorSel_Enil))"
      let n = "CminorSel_Eop(Ointconst(n), CminorSel_Enil)"
      def(imm, (
        $|∀ a : Cminorsel_expr, ∀ n : Word[32], \{imm}(a, n) ==
        #|  (if n == integers_zero { a }
        $|   else if integers_ltu(n, \{bound}) {
        #|     match a {
        $|       CminorSel_Eop(\{constant}(k), CminorSel_Enil) =>
        $|         CminorSel_Eop(\{constant}(\{shift}(k, n)), CminorSel_Enil);
        $|       CminorSel_Eop(O\{name}imm(k), CminorSel_Econs(t, CminorSel_Enil)) =>
        $|         if integers_ltu(integers_add(n, k), \{bound}) {
        $|           CminorSel_Eop(O\{name}imm(integers_add(n, k)), CminorSel_Econs(t, CminorSel_Enil))
        $|         } else { \{normal} };
        $|       other => \{normal}
        #|     }
        #|   } else {
        $|     CminorSel_Eop(O\{name}, CminorSel_Econs(a, CminorSel_Econs(\{n}, CminorSel_Enil)))
        #|   })
      ))
      def(prefix + name, (
        $|∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr, \{prefix}\{name}(a, b) == (match b {
        $|  \{n} => \{imm}(a, n);
        $|  other => CminorSel_Eop(O\{name}, CminorSel_Econs(a, CminorSel_Econs(b, CminorSel_Enil)))
        #|})
      ))
    }
    let name = "shrx" + suffix + "imm"
    def(prefix + name, (
      $|∀ a : Cminorsel_expr, ∀ n : Word[32], \{prefix}\{name}(a, n) ==
      $|  (if n == integers_zero { a } else { CminorSel_Eop(O\{name}(n), CminorSel_Econs(a, CminorSel_Enil)) })
    ))
  }
}

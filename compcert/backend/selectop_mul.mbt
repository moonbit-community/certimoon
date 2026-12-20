// Multiplication from CompCert v3.18, riscV/SelectOp.vp and SelectLong.vp.
// See selectop.mbt and selectlong.mbt for the licenses. The two-shift
// case binds its input once, even when one of the shifts is by zero.

///|
fn define_selectop_multiplication() -> Unit raise {
  let arg = (a : String) => "CminorSel_Econs(\{a}, CminorSel_Enil)"
  let binary = (op : String, a : String, b : String) =>
    "CminorSel_Eop(O\{op}, CminorSel_Econs(\{a}, \{arg(b)}))"
  for long in [false, true] {
    let (prefix, suffix, word, _, constant) = selectop_width(long)
    let literal = (x : String) => "CminorSel_Eop(\{constant}(\{x}), CminorSel_Enil)"
    let mul = "mul" + suffix
    let imm = prefix + mul + "imm"
    let add = "add" + suffix
    let shift = prefix + "shl" + suffix + "imm"
    let bits = if long { "int64_one_bits'" } else { "integers_one_bits" }
    let plain = if long { binary(mul, "a", "selectlong_longconst(n)") } else {
      binary(mul, literal("n"), "a")
    }
    let local_arg = "CminorSel_Eletvar(0)"
    def(imm + "_base", (
      $|∀ n : \{word}, ∀ a : Cminorsel_expr, \{imm}_base(n, a) == (match \{bits}(n) {
      $|  CONS(i, NIL) => \{shift}(a, i);
      $|  CONS(i, CONS(j, NIL)) =>
      $|    CminorSel_Elet(a, \{prefix}\{add}(\{shift}(\{local_arg}, i), \{shift}(\{local_arg}, j)));
      $|  other => \{plain}
      #|})
    ))
    def(imm, (
      $|∀ n : \{word}, ∀ a : Cminorsel_expr, \{imm}(n, a) ==
      $|  (if n == integers_zero { \{literal("integers_zero")} }
      #|   else if n == integers_one { a }
      #|   else { match a {
      $|     \{literal("k")} => \{literal("integers_mul(n, k)")};
      $|     CminorSel_Eop(O\{add}imm(k), \{arg("t")}) =>
      $|       \{prefix}\{add}imm(integers_mul(n, k), \{imm}_base(n, t));
      $|     other => \{imm}_base(n, a)
      #|   } })
    ))
    def(prefix + mul, (
      $|∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr, \{prefix}\{mul}(a, b) == (match (a, b) {
      $|  (\{literal("n")}, t) => \{imm}(n, t);
      $|  (t, \{literal("n")}) => \{imm}(n, t);
      $|  other => \{binary(mul, "a", "b")}
      #|})
    ))
  }
  // RV64 obtains the high half of a 32-bit product by widening both
  // operands, multiplying at 64 bits, shifting right and narrowing.
  for (op, ext, shr) in [("mulhs", "signed", "shrl"), ("mulhu", "unsigned", "shrlu")] {
    let cast = (a : String) => "CminorSel_Eop(Ocast32\{ext}, \{arg(a)})"
    let product = binary("mull", cast("a"), cast("b"))
    let high = "CminorSel_Eop(O\{shr}imm(integers_repr(int_of_num(32))), \{arg(product)})"
    def("selectop_" + op, (
      $|∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr, selectop_\{op}(a, b) ==
      $|  CminorSel_Eop(Olowlong, \{arg(high)})
    ))
  }
}

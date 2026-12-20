// SelectOp.vp and SelectLong.vp, integer and pointer addition and
// subtraction on RV64. See selectop.mbt and selectlong.mbt.

///|
fn define_selectop_addition() -> Unit raise {
  let arg = (a : String) => "CminorSel_Econs(\{a}, CminorSel_Enil)"
  let stack = (ofs : String) => "CminorSel_Eop(Oaddrstack(\{ofs}), CminorSel_Enil)"
  for long in [false, true] {
    let (prefix, suffix, word, _, constant) = selectop_width(long)
    let offset = if long { "ptrofs_of_int64" } else { "ptrofs_of_int" }
    let add = "add" + suffix
    let sub = "sub" + suffix
    let imm = prefix + add + "imm"
    let literal = (n : String) => "CminorSel_Eop(\{constant}(\{n}), CminorSel_Enil)"
    let increment = (n : String, a : String) => "CminorSel_Eop(O\{add}imm(\{n}), \{arg(a)})"
    let binary = (op : String, a : String, b : String) =>
      "CminorSel_Eop(O\{op}, CminorSel_Econs(\{a}, \{arg(b)}))"
    let delta = "integers_add(\{offset}(n), ofs)"
    def(imm, (
      $|∀ n : \{word}, ∀ a : Cminorsel_expr, \{imm}(n, a) ==
      #|  (if n == integers_zero { a } else { match a {
      $|    \{literal("k")} => \{literal("integers_add(n, k)")};
      $|    CminorSel_Eop(Oaddrsymbol(id, ofs), CminorSel_Enil) => CminorSel_Eop(Oaddrsymbol(id, \{delta}), CminorSel_Enil);
      $|    \{stack("ofs")} => \{stack(delta)};
      $|    \{increment("k", "t")} => \{increment("integers_add(n, k)", "t")};
      $|    other => \{increment("n", "a")}
      #|  } })
    ))
    let left = increment("i", "x")
    let right = increment("j", "y")
    let raised = stack("integers_add(\{offset}(i), ofs)")
    let lowered = stack("integers_add(ofs, \{offset}(j))")
    def(prefix + add, (
      $|∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr, \{prefix}\{add}(a, b) == (match (a, b) {
      $|  (\{literal("i")}, y) => \{imm}(i, y);
      $|  (x, \{literal("j")}) => \{imm}(j, x);
      $|  (\{left}, \{right}) => \{imm}(integers_add(i, j), \{binary(add, "x", "y")});
      $|  (\{left}, \{stack("ofs")}) => \{binary(add, raised, "x")};
      $|  (\{stack("ofs")}, \{right}) => \{binary(add, lowered, "y")};
      $|  (\{left}, y) => \{imm}(i, \{binary(add, "x", "y")});
      $|  (x, \{right}) => \{imm}(j, \{binary(add, "x", "y")});
      $|  other => \{binary(add, "a", "b")}
      #|})
    ))
    def(prefix + sub, (
      $|∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr, \{prefix}\{sub}(a, b) == (match (a, b) {
      $|  (x, \{literal("j")}) => \{imm}(integers_neg(j), x);
      $|  (\{left}, \{right}) => \{imm}(integers_sub(i, j), \{binary(sub, "x", "y")});
      $|  (\{left}, y) => \{imm}(i, \{binary(sub, "x", "y")});
      $|  (x, \{right}) => \{imm}(integers_neg(j), \{binary(sub, "x", "y")});
      $|  other => \{binary(sub, "a", "b")}
      #|})
    ))
  }
}

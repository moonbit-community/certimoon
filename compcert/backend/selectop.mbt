// CompCert v3.18, riscV/SelectOp.vp and SelectOpproof.v, by Xavier
// Leroy (INRIA) and Prashanth Mundkur (SRI International). Copyright
// INRIA. Distributed under the INRIA Non-Commercial License Agreement.
// The SRI contributions are adapted under its contributor agreement
// with INRIA. See LICENSE.
//
// Direct constructors cover stack and symbol addresses, base integer
// division and remainder, floating-point arithmetic and comparisons,
// conversions and conditional selection. selectop_inversion.mbt provides
// common inversion lemmas for the smart constructors. selectop_address.mbt
// proves addressing selection and selectop_builtin.mbt covers builtin
// arguments. selectop_bitwise.mbt, selectop_cast.mbt and selectop_shift*.mbt
// cover masks, casts, negation, floatofint and floatofintu folding, and
// shifts. selectop_add*.mbt, selectop_compare*.mbt and selectop_mul*.mbt
// cover addition, subtraction, comparisons and multiplication, including
// high products via RV64 widening. platform_builtin is deferred.

///|
let selectop_unary : Array[String] = [
  "negf", "absf", "negfs", "absfs", "singleoffloat", "floatofsingle",
]

///|
let selectop_binary : Array[String] = ["addf", "subf", "mulf", "addfs", "subfs", "mulfs"]

///|
let selectop_conversions : Array[String] = [
  "intoffloat", "intuoffloat", "intofsingle", "intuofsingle", "singleofint", "singleofintu",
]

///|
let selectop_division : Array[(String, String)] = [
  ("divs", "Odiv"), ("mods", "Omod"), ("divu", "Odivu"), ("modu", "Omodu"),
]

///|
fn define_selectop_direct() -> Unit raise {
  def("selectop_addrsymbol", (
    #|∀ id : Positive, ∀ ofs : Word[64],
    #|selectop_addrsymbol(id, ofs) == CminorSel_Eop(Oaddrsymbol(id, ofs), CminorSel_Enil)
  ))
  def("selectop_addrstack", (
    #|∀ ofs : Word[64], selectop_addrstack(ofs) == CminorSel_Eop(Oaddrstack(ofs), CminorSel_Enil)
  ))
  let one = "CminorSel_Econs(a, CminorSel_Enil)"
  let two = "CminorSel_Econs(a, CminorSel_Econs(b, CminorSel_Enil))"
  for name in selectop_unary + selectop_conversions {
    def("selectop_" + name, "∀ a : Cminorsel_expr, selectop_\{name}(a) == CminorSel_Eop(O\{name}, \{one})")
  }
  let args = "∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr, "
  for name in selectop_binary {
    def("selectop_" + name, args + "selectop_\{name}(a, b) == CminorSel_Eop(O\{name}, \{two})")
  }
  for (name, cond) in [("compf", "Ccompf"), ("compfs", "Ccompfs")] {
    def("selectop_" + name, "∀ c : Comparison, " + args +
      "selectop_\{name}(c, a, b) == CminorSel_Eop(Ocmp(\{cond}(c)), \{two})")
  }
  for (name, op) in selectop_division {
    def("selectop_\{name}_base", args + "selectop_\{name}_base(a, b) == CminorSel_Eop(\{op}, \{two})")
  }
}

///|
fn define_selectop_select() -> Unit raise {
  def("selectop_select_supported", (
    #|∀ ty : Typ, selectop_select_supported(ty) ==
    #|  (match ty { Tint => T; Tlong => archi_ptr64; other => F })
  ))
  // Eliminate the extra xor-immediate for integer >= and <= by
  // negating the condition and exchanging the two selected operands.
  def("selectop_select_swap", (
    #|∀ cond : Condition, selectop_select_swap(cond) == (match cond {
    #|  Ccomp(c) => c == Cge || c == Cle;
    #|  Ccompu(c) => c == Cge || c == Cle;
    #|  Ccompimm(c, n) => c == Cge || c == Cle;
    #|  Ccompuimm(c, n) => c == Cge || c == Cle;
    #|  Ccompl(c) => c == Cge || c == Cle;
    #|  Ccomplu(c) => c == Cge || c == Cle;
    #|  Ccomplimm(c, l) => c == Cge || c == Cle;
    #|  Ccompluimm(c, l) => c == Cge || c == Cle;
    #|  other => F
    #|})
  ))
  def("selectop_select", (
    #|∀ ty : Typ, ∀ cond : Condition, ∀ al : Cminorsel_exprlist, ∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr,
    #|selectop_select(ty, cond, al, a, b) ==
    #|  (if selectop_select_swap(cond) {
    #|    CminorSel_Eop(Osel(negate_condition(cond), ty), CminorSel_Econs(b, CminorSel_Econs(a, al)))
    #|  } else { CminorSel_Eop(Osel(cond, ty), CminorSel_Econs(a, CminorSel_Econs(b, al))) })
  ))
}

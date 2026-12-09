// CompCert's cfrontend/Cshmgen.v (v3.18), by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. See LICENSE.
//
// All of Cshmgen.v is ported. The source program's AST projection is
// explicit. bind and bind2 implement the error monad. HOL comparisons
// replace the decision procedures. The mutual expression translation
// recurs once into a pair of results, with a separate projection per mode.

///|
fn cshmgen_error(message : String) -> String {
  "Error(msg(\{@lib.coq_string(message)}))"
}

///|
fn define_cshmgen_casts() -> Unit raise {
  for (kind, ty) in [
    ("int", "Word[32]"), ("long", "Word[64]"),
    ("float", "Word[64]"), ("single", "Word[32]"),
  ] {
    def("cshmgen_make_\{kind}const",
      "∀ n : \{ty}, cshmgen_make_\{kind}const(n) == Csharpminor_Econst(Csharpminor_O\{kind}const(n))")
  }
  def("cshmgen_make_ptrofsconst",
    "∀ n : Int, cshmgen_make_ptrofsconst(n) == (if archi_ptr64 { cshmgen_make_longconst(integers_repr(n)) } else { cshmgen_make_intconst(integers_repr(n)) })")
  for op in ["singleoffloat", "floatofsingle"] {
    def("cshmgen_make_" + op,
      "∀ e : Csharpminor_expr, cshmgen_make_\{op}(e) == Csharpminor_Eunop(Cminor_O\{op}, e)")
  }
  for (sg, unsg) in [
    ("floatofint", "floatofintu"), ("singleofint", "singleofintu"),
    ("intoffloat", "intuoffloat"), ("intofsingle", "intuofsingle"),
    ("longofint", "longofintu"), ("floatoflong", "floatoflongu"),
    ("singleoflong", "singleoflongu"), ("longoffloat", "longuoffloat"),
    ("longofsingle", "longuofsingle"),
  ] {
    def("cshmgen_make_" + sg,
      "∀ e : Csharpminor_expr, ∀ si : Ctypes_signedness, cshmgen_make_\{sg}(e, si) == (match si { Ctypes_Signed => Csharpminor_Eunop(Cminor_O\{sg}, e); Ctypes_Unsigned => Csharpminor_Eunop(Cminor_O\{unsg}, e) })")
  }
  def("cshmgen_make_cmpu_ne_zero",
    (
      #|∀ e : Csharpminor_expr, cshmgen_make_cmpu_ne_zero(e) == match e {
      #|  Csharpminor_Ebinop(Cminor_Ocmp(c), a, b) => e;
      #|  Csharpminor_Ebinop(Cminor_Ocmpu(c), a, b) => e;
      #|  Csharpminor_Ebinop(Cminor_Ocmpf(c), a, b) => e;
      #|  Csharpminor_Ebinop(Cminor_Ocmpfs(c), a, b) => e;
      #|  Csharpminor_Ebinop(Cminor_Ocmpl(c), a, b) => e;
      #|  Csharpminor_Ebinop(Cminor_Ocmplu(c), a, b) => e;
      #|  other => Csharpminor_Ebinop(Cminor_Ocmpu(Cne), e, cshmgen_make_intconst(integers_zero))
      #|}
    ))
  for op in ["sizeof", "alignof"] {
    let err = cshmgen_error("incomplete type")
    def("cshmgen_" + op,
      "∀ ce : Ctypes_composite_env, ∀ t : Ctypes_type, cshmgen_\{op}(ce, t) == (if ctypes_complete_type(ce, t) { OK(ctypes_\{op}(ce, t)) } else { \{err} })")
  }
  def("cshmgen_make_cast_int",
    (
      #|∀ e : Csharpminor_expr, ∀ sz : Ctypes_intsize, ∀ si : Ctypes_signedness,
      #|cshmgen_make_cast_int(e, sz, si) == match (sz, si) {
      #|  (Ctypes_I8, Ctypes_Signed) => Csharpminor_Eunop(Cminor_Ocast8signed, e);
      #|  (Ctypes_I8, Ctypes_Unsigned) => Csharpminor_Eunop(Cminor_Ocast8unsigned, e);
      #|  (Ctypes_I16, Ctypes_Signed) => Csharpminor_Eunop(Cminor_Ocast16signed, e);
      #|  (Ctypes_I16, Ctypes_Unsigned) => Csharpminor_Eunop(Cminor_Ocast16unsigned, e);
      #|  (Ctypes_I32, s) => e;
      #|  (Ctypes_IBool, s) => cshmgen_make_cmpu_ne_zero(e)
      #|}
    ))
  let bad_cast = cshmgen_error("Cshmgen.make_cast")
  def("cshmgen_make_cast",
    (
      $|∀ t1 : Ctypes_type, ∀ t2 : Ctypes_type, ∀ e : Csharpminor_expr,
      $|cshmgen_make_cast(t1, t2, e) == match cop_classify_cast(t1, t2) {
      $|  Cop_cast_case_pointer => OK(e);
      $|  Cop_cast_case_i2i(sz, si) => OK(cshmgen_make_cast_int(e, sz, si));
      $|  Cop_cast_case_f2f => OK(e);
      $|  Cop_cast_case_s2s => OK(e);
      $|  Cop_cast_case_f2s => OK(cshmgen_make_singleoffloat(e));
      $|  Cop_cast_case_s2f => OK(cshmgen_make_floatofsingle(e));
      $|  Cop_cast_case_i2f(si) => OK(cshmgen_make_floatofint(e, si));
      $|  Cop_cast_case_i2s(si) => OK(cshmgen_make_singleofint(e, si));
      $|  Cop_cast_case_f2i(sz, si) => OK(cshmgen_make_cast_int(cshmgen_make_intoffloat(e, si), sz, si));
      $|  Cop_cast_case_s2i(sz, si) => OK(cshmgen_make_cast_int(cshmgen_make_intofsingle(e, si), sz, si));
      $|  Cop_cast_case_l2l => OK(e);
      $|  Cop_cast_case_i2l(si) => OK(cshmgen_make_longofint(e, si));
      $|  Cop_cast_case_l2i(sz, si) => OK(cshmgen_make_cast_int(Csharpminor_Eunop(Cminor_Ointoflong, e), sz, si));
      $|  Cop_cast_case_l2f(si) => OK(cshmgen_make_floatoflong(e, si));
      $|  Cop_cast_case_l2s(si) => OK(cshmgen_make_singleoflong(e, si));
      $|  Cop_cast_case_f2l(si) => OK(cshmgen_make_longoffloat(e, si));
      $|  Cop_cast_case_s2l(si) => OK(cshmgen_make_longofsingle(e, si));
      $|  Cop_cast_case_i2bool => OK(cshmgen_make_cmpu_ne_zero(e));
      $|  Cop_cast_case_f2bool => OK(Csharpminor_Ebinop(Cminor_Ocmpf(Cne), e, cshmgen_make_floatconst(float_zero)));
      $|  Cop_cast_case_s2bool => OK(Csharpminor_Ebinop(Cminor_Ocmpfs(Cne), e, cshmgen_make_singleconst(float32_zero)));
      $|  Cop_cast_case_l2bool => OK(Csharpminor_Ebinop(Cminor_Ocmplu(Cne), e, cshmgen_make_longconst(integers_zero)));
      $|  Cop_cast_case_struct(id1, id2) => OK(e);
      $|  Cop_cast_case_union(id1, id2) => OK(e);
      $|  Cop_cast_case_void => OK(e);
      $|  Cop_cast_case_default => \{bad_cast}
      $|}
    ))
}

///|
fn define_cshmgen_unary() -> Unit raise {
  def("cshmgen_make_boolean",
    (
      #|∀ e : Csharpminor_expr, ∀ ty : Ctypes_type, cshmgen_make_boolean(e, ty) == match cop_classify_bool(ty) {
      #|  Cop_bool_case_i => cshmgen_make_cmpu_ne_zero(e);
      #|  Cop_bool_case_f => Csharpminor_Ebinop(Cminor_Ocmpf(Cne), e, cshmgen_make_floatconst(float_zero));
      #|  Cop_bool_case_s => Csharpminor_Ebinop(Cminor_Ocmpfs(Cne), e, cshmgen_make_singleconst(float32_zero));
      #|  Cop_bool_case_l => Csharpminor_Ebinop(Cminor_Ocmplu(Cne), e, cshmgen_make_longconst(integers_zero));
      #|  Cop_bool_default => e
      #|}
    ))
  let bad_notbool = cshmgen_error("Cshmgen.make_notbool")
  def("cshmgen_make_notbool",
    (
      $|∀ e : Csharpminor_expr, ∀ ty : Ctypes_type, cshmgen_make_notbool(e, ty) == match cop_classify_bool(ty) {
      $|  Cop_bool_case_i => OK(Csharpminor_Ebinop(Cminor_Ocmpu(Ceq), e, cshmgen_make_intconst(integers_zero)));
      $|  Cop_bool_case_f => OK(Csharpminor_Ebinop(Cminor_Ocmpf(Ceq), e, cshmgen_make_floatconst(float_zero)));
      $|  Cop_bool_case_s => OK(Csharpminor_Ebinop(Cminor_Ocmpfs(Ceq), e, cshmgen_make_singleconst(float32_zero)));
      $|  Cop_bool_case_l => OK(Csharpminor_Ebinop(Cminor_Ocmplu(Ceq), e, cshmgen_make_longconst(integers_zero)));
      $|  Cop_bool_default => \{bad_notbool}
      $|}
    ))
  let bad_neg = cshmgen_error("Cshmgen.make_neg")
  def("cshmgen_make_neg",
    (
      $|∀ e : Csharpminor_expr, ∀ ty : Ctypes_type, cshmgen_make_neg(e, ty) == match cop_classify_neg(ty) {
      $|  Cop_neg_case_i(sg) => OK(Csharpminor_Eunop(Cminor_Onegint, e));
      $|  Cop_neg_case_f => OK(Csharpminor_Eunop(Cminor_Onegf, e));
      $|  Cop_neg_case_s => OK(Csharpminor_Eunop(Cminor_Onegfs, e));
      $|  Cop_neg_case_l(sg) => OK(Csharpminor_Eunop(Cminor_Onegl, e));
      $|  Cop_neg_default => \{bad_neg}
      $|}
    ))
  let bad_absfloat = cshmgen_error("Cshmgen.make_absfloat")
  def("cshmgen_make_absfloat",
    (
      $|∀ e : Csharpminor_expr, ∀ ty : Ctypes_type, cshmgen_make_absfloat(e, ty) == match cop_classify_neg(ty) {
      $|  Cop_neg_case_i(sg) => OK(Csharpminor_Eunop(Cminor_Oabsf, cshmgen_make_floatofint(e, sg)));
      $|  Cop_neg_case_f => OK(Csharpminor_Eunop(Cminor_Oabsf, e));
      $|  Cop_neg_case_s => OK(Csharpminor_Eunop(Cminor_Oabsf, cshmgen_make_floatofsingle(e)));
      $|  Cop_neg_case_l(sg) => OK(Csharpminor_Eunop(Cminor_Oabsf, cshmgen_make_floatoflong(e, sg)));
      $|  Cop_neg_default => \{bad_absfloat}
      $|}
    ))
  let bad_notint = cshmgen_error("Cshmgen.make_notint")
  def("cshmgen_make_notint",
    (
      $|∀ e : Csharpminor_expr, ∀ ty : Ctypes_type, cshmgen_make_notint(e, ty) == match cop_classify_notint(ty) {
      $|  Cop_notint_case_i(sg) => OK(Csharpminor_Eunop(Cminor_Onotint, e));
      $|  Cop_notint_case_l(sg) => OK(Csharpminor_Eunop(Cminor_Onotl, e));
      $|  Cop_notint_default => \{bad_notint}
      $|}
    ))
}

///|
fn define_cshmgen_binary() -> Unit raise {
  let operands = "∀ e1 : Csharpminor_expr, ∀ t1 : Ctypes_type, ∀ e2 : Csharpminor_expr, ∀ t2 : Ctypes_type,"
  // The two constructors cast their operands in the same order. The
  // integer-only constructor rejects float and single operations.
  for ints_only in [false, true] {
    let name = if ints_only { "cshmgen_make_binarith_int" } else { "cshmgen_make_binarith" }
    let operators = if ints_only {
      ("∀ iop : Cminor_binary_operation, ∀ iopu : Cminor_binary_operation, ∀ lop : Cminor_binary_operation, ∀ lopu : Cminor_binary_operation,", "iop, iopu, lop, lopu")
    } else {
      ("∀ iop : Cminor_binary_operation, ∀ iopu : Cminor_binary_operation, ∀ fop : Cminor_binary_operation, ∀ sop : Cminor_binary_operation, ∀ lop : Cminor_binary_operation, ∀ lopu : Cminor_binary_operation,", "iop, iopu, fop, sop, lop, lopu")
    }
    let err = cshmgen_error(if ints_only { "Cshmgen.make_binarith_int" } else { "Cshmgen.make_binarith" })
    let float_case = if ints_only { err } else { "OK(Csharpminor_Ebinop(fop, a, b))" }
    let single_case = if ints_only { err } else { "OK(Csharpminor_Ebinop(sop, a, b))" }
    def(name,
      (
        $|\{operators.0} \{operands}
        $|\{name}(\{operators.1}, e1, t1, e2, t2) ==
        $|  ((c : Cop_binarith_cases) =>
        $|    ((t : Ctypes_type) =>
        $|      bind(cshmgen_make_cast(t1, t, e1), (a : Csharpminor_expr) =>
        $|      bind(cshmgen_make_cast(t2, t, e2), (b : Csharpminor_expr) =>
        $|        match c {
        $|          Cop_bin_case_i(Ctypes_Signed) => OK(Csharpminor_Ebinop(iop, a, b));
        $|          Cop_bin_case_i(Ctypes_Unsigned) => OK(Csharpminor_Ebinop(iopu, a, b));
        $|          Cop_bin_case_f => \{float_case};
        $|          Cop_bin_case_s => \{single_case};
        $|          Cop_bin_case_l(Ctypes_Signed) => OK(Csharpminor_Ebinop(lop, a, b));
        $|          Cop_bin_case_l(Ctypes_Unsigned) => OK(Csharpminor_Ebinop(lopu, a, b));
        $|          Cop_bin_default => \{err}
        $|        } )))(cop_binarith_type(c)))(cop_classify_binarith(t1, t2))
      ))
  }
  def("cshmgen_make_add_ptr_int",
    (
      #|∀ ce : Ctypes_composite_env, ∀ t : Ctypes_type, ∀ si : Ctypes_signedness, ∀ e1 : Csharpminor_expr, ∀ e2 : Csharpminor_expr,
      #|cshmgen_make_add_ptr_int(ce, t, si, e1, e2) ==
      #|  bind(cshmgen_sizeof(ce, t), (sz : Int) =>
      #|    if archi_ptr64 {
      #|      OK(Csharpminor_Ebinop(Cminor_Oaddl, e1, Csharpminor_Ebinop(Cminor_Omull,
      #|        cshmgen_make_longconst(integers_repr(sz)), cshmgen_make_longofint(e2, si))))
      #|    } else {
      #|      OK(Csharpminor_Ebinop(Cminor_Oadd, e1, Csharpminor_Ebinop(Cminor_Omul,
      #|        cshmgen_make_intconst(integers_repr(sz)), e2)))
      #|    })
    ))
  def("cshmgen_make_add_ptr_long",
    (
      #|∀ ce : Ctypes_composite_env, ∀ t : Ctypes_type, ∀ e1 : Csharpminor_expr, ∀ e2 : Csharpminor_expr,
      #|cshmgen_make_add_ptr_long(ce, t, e1, e2) ==
      #|  bind(cshmgen_sizeof(ce, t), (sz : Int) =>
      #|    if archi_ptr64 {
      #|      OK(Csharpminor_Ebinop(Cminor_Oaddl, e1, Csharpminor_Ebinop(Cminor_Omull,
      #|        cshmgen_make_longconst(integers_repr(sz)), e2)))
      #|    } else {
      #|      OK(Csharpminor_Ebinop(Cminor_Oadd, e1, Csharpminor_Ebinop(Cminor_Omul,
      #|        cshmgen_make_intconst(integers_repr(sz)), Csharpminor_Eunop(Cminor_Ointoflong, e2))))
      #|    })
    ))
  def("cshmgen_make_add",
    (
      $|∀ ce : Ctypes_composite_env, \{operands}
      $|cshmgen_make_add(ce, e1, t1, e2, t2) == match cop_classify_add(t1, t2) {
      $|  Cop_add_case_pi(t, si) => cshmgen_make_add_ptr_int(ce, t, si, e1, e2);
      $|  Cop_add_case_pl(t) => cshmgen_make_add_ptr_long(ce, t, e1, e2);
      $|  Cop_add_case_ip(si, t) => cshmgen_make_add_ptr_int(ce, t, si, e2, e1);
      $|  Cop_add_case_lp(t) => cshmgen_make_add_ptr_long(ce, t, e2, e1);
      $|  Cop_add_default => cshmgen_make_binarith(Cminor_Oadd, Cminor_Oadd, Cminor_Oaddf,
      $|    Cminor_Oaddfs, Cminor_Oaddl, Cminor_Oaddl, e1, t1, e2, t2)
      $|}
    ))
  def("cshmgen_make_sub",
    (
      $|∀ ce : Ctypes_composite_env, \{operands}
      $|cshmgen_make_sub(ce, e1, t1, e2, t2) == match cop_classify_sub(t1, t2) {
      $|  Cop_sub_case_pi(t, si) => bind(cshmgen_sizeof(ce, t), (sz : Int) =>
      $|    if archi_ptr64 {
      $|      OK(Csharpminor_Ebinop(Cminor_Osubl, e1, Csharpminor_Ebinop(Cminor_Omull,
      $|        cshmgen_make_longconst(integers_repr(sz)), cshmgen_make_longofint(e2, si))))
      $|    } else {
      $|      OK(Csharpminor_Ebinop(Cminor_Osub, e1, Csharpminor_Ebinop(Cminor_Omul,
      $|        cshmgen_make_intconst(integers_repr(sz)), e2)))
      $|    });
      $|  Cop_sub_case_pp(t) => bind(cshmgen_sizeof(ce, t), (sz : Int) =>
      $|    if archi_ptr64 {
      $|      OK(Csharpminor_Ebinop(Cminor_Odivl, Csharpminor_Ebinop(Cminor_Osubl, e1, e2),
      $|        cshmgen_make_longconst(integers_repr(sz))))
      $|    } else {
      $|      OK(Csharpminor_Ebinop(Cminor_Odiv, Csharpminor_Ebinop(Cminor_Osub, e1, e2),
      $|        cshmgen_make_intconst(integers_repr(sz))))
      $|    });
      $|  Cop_sub_case_pl(t) => bind(cshmgen_sizeof(ce, t), (sz : Int) =>
      $|    if archi_ptr64 {
      $|      OK(Csharpminor_Ebinop(Cminor_Osubl, e1, Csharpminor_Ebinop(Cminor_Omull,
      $|        cshmgen_make_longconst(integers_repr(sz)), e2)))
      $|    } else {
      $|      OK(Csharpminor_Ebinop(Cminor_Osub, e1, Csharpminor_Ebinop(Cminor_Omul,
      $|        cshmgen_make_intconst(integers_repr(sz)), Csharpminor_Eunop(Cminor_Ointoflong, e2))))
      $|    });
      $|  Cop_sub_default => cshmgen_make_binarith(Cminor_Osub, Cminor_Osub, Cminor_Osubf,
      $|    Cminor_Osubfs, Cminor_Osubl, Cminor_Osubl, e1, t1, e2, t2)
      $|}
    ))
  for (op, constructors) in [
    ("mul", ["mul", "mul", "mulf", "mulfs", "mull", "mull"]),
    ("div", ["div", "divu", "divf", "divfs", "divl", "divlu"]),
    ("mod", ["mod", "modu", "modl", "modlu"]),
    ("and", ["and", "and", "andl", "andl"]),
    ("or", ["or", "or", "orl", "orl"]),
    ("xor", ["xor", "xor", "xorl", "xorl"]),
  ] {
    let make = if constructors.length() == 4 { "cshmgen_make_binarith_int" } else { "cshmgen_make_binarith" }
    let args = constructors.map(op => "Cminor_O" + op).join(", ")
    def("cshmgen_make_" + op,
      "\{operands} cshmgen_make_\{op}(e1, t1, e2, t2) == \{make}(\{args}, e1, t1, e2, t2)")
  }
  let bad_shl = cshmgen_error("Cshmgen.make_shl")
  def("cshmgen_make_shl",
    (
      $|\{operands} cshmgen_make_shl(e1, t1, e2, t2) == match cop_classify_shift(t1, t2) {
      $|  Cop_shift_case_ii(sg) => OK(Csharpminor_Ebinop(Cminor_Oshl, e1, e2));
      $|  Cop_shift_case_li(sg) => OK(Csharpminor_Ebinop(Cminor_Oshll, e1, e2));
      $|  Cop_shift_case_il(sg) => OK(Csharpminor_Ebinop(Cminor_Oshl, e1, Csharpminor_Eunop(Cminor_Ointoflong, e2)));
      $|  Cop_shift_case_ll(sg) => OK(Csharpminor_Ebinop(Cminor_Oshll, e1, Csharpminor_Eunop(Cminor_Ointoflong, e2)));
      $|  Cop_shift_default => \{bad_shl}
      $|}
    ))
  let bad_shr = cshmgen_error("Cshmgen.make_shr")
  def("cshmgen_make_shr",
    (
      $|\{operands} cshmgen_make_shr(e1, t1, e2, t2) == match cop_classify_shift(t1, t2) {
      $|  Cop_shift_case_ii(Ctypes_Signed) => OK(Csharpminor_Ebinop(Cminor_Oshr, e1, e2));
      $|  Cop_shift_case_ii(Ctypes_Unsigned) => OK(Csharpminor_Ebinop(Cminor_Oshru, e1, e2));
      $|  Cop_shift_case_li(Ctypes_Signed) => OK(Csharpminor_Ebinop(Cminor_Oshrl, e1, e2));
      $|  Cop_shift_case_li(Ctypes_Unsigned) => OK(Csharpminor_Ebinop(Cminor_Oshrlu, e1, e2));
      $|  Cop_shift_case_il(Ctypes_Signed) => OK(Csharpminor_Ebinop(Cminor_Oshr, e1, Csharpminor_Eunop(Cminor_Ointoflong, e2)));
      $|  Cop_shift_case_il(Ctypes_Unsigned) => OK(Csharpminor_Ebinop(Cminor_Oshru, e1, Csharpminor_Eunop(Cminor_Ointoflong, e2)));
      $|  Cop_shift_case_ll(Ctypes_Signed) => OK(Csharpminor_Ebinop(Cminor_Oshrl, e1, Csharpminor_Eunop(Cminor_Ointoflong, e2)));
      $|  Cop_shift_case_ll(Ctypes_Unsigned) => OK(Csharpminor_Ebinop(Cminor_Oshrlu, e1, Csharpminor_Eunop(Cminor_Ointoflong, e2)));
      $|  Cop_shift_default => \{bad_shr}
      $|}
    ))
  def("cshmgen_make_cmp_ptr",
    "∀ c : Comparison, ∀ e1 : Csharpminor_expr, ∀ e2 : Csharpminor_expr, cshmgen_make_cmp_ptr(c, e1, e2) == Csharpminor_Ebinop((if archi_ptr64 { Cminor_Ocmplu(c) } else { Cminor_Ocmpu(c) }), e1, e2)")
  def("cshmgen_make_cmp",
    (
      $|∀ c : Comparison, \{operands}
      $|cshmgen_make_cmp(c, e1, t1, e2, t2) == match cop_classify_cmp(t1, t2) {
      $|  Cop_cmp_case_pp => OK(cshmgen_make_cmp_ptr(c, e1, e2));
      $|  Cop_cmp_case_pi(si) => OK(cshmgen_make_cmp_ptr(c, e1,
      $|    if archi_ptr64 { cshmgen_make_longofint(e2, si) } else { e2 }));
      $|  Cop_cmp_case_ip(si) => OK(cshmgen_make_cmp_ptr(c,
      $|    if archi_ptr64 { cshmgen_make_longofint(e1, si) } else { e1 }, e2));
      $|  Cop_cmp_case_pl => OK(cshmgen_make_cmp_ptr(c, e1,
      $|    if archi_ptr64 { e2 } else { Csharpminor_Eunop(Cminor_Ointoflong, e2) }));
      $|  Cop_cmp_case_lp => OK(cshmgen_make_cmp_ptr(c,
      $|    if archi_ptr64 { e1 } else { Csharpminor_Eunop(Cminor_Ointoflong, e1) }, e2));
      $|  Cop_cmp_default => cshmgen_make_binarith(Cminor_Ocmp(c), Cminor_Ocmpu(c), Cminor_Ocmpf(c),
      $|    Cminor_Ocmpfs(c), Cminor_Ocmpl(c), Cminor_Ocmplu(c), e1, t1, e2, t2)
      $|}
    ))
}

///|
fn define_cshmgen_access() -> Unit raise {
  let bounds = "int_of_num(0) <= pos && int_of_num(0) < width && pos + width <= cop_bitsize_carrier(sz)"
  let bad_extract = cshmgen_error("Cshmgen.extract_bitfield")
  def("cshmgen_make_extract_bitfield",
    (
      $|∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ pos : Int, ∀ width : Int, ∀ addr : Csharpminor_expr,
      $|cshmgen_make_extract_bitfield(sz, sg, pos, width, addr) ==
      $|  (if \{bounds} {
      $|    OK(Csharpminor_Ebinop((if sz == Ctypes_IBool || sg == Ctypes_Unsigned { Cminor_Oshru } else { Cminor_Oshr }),
      $|      Csharpminor_Ebinop(Cminor_Oshl, Csharpminor_Eload(cop_chunk_for_carrier(sz), addr),
      $|        cshmgen_make_intconst(integers_repr(int_of_num(32) - cop_first_bit(sz, pos, width) - width))),
      $|      cshmgen_make_intconst(integers_repr(int_of_num(32) - width))))
      $|  } else { \{bad_extract} })
    ))
  let bad_load = cshmgen_error("Cshmgen.make_load")
  def("cshmgen_make_load",
    (
      $|∀ addr : Csharpminor_expr, ∀ ty : Ctypes_type, ∀ bf : Ctypes_bitfield,
      $|cshmgen_make_load(addr, ty, bf) == match bf {
      $|  Ctypes_Full => match ctypes_access_mode(ty) {
      $|    Ctypes_By_value(chunk) => OK(Csharpminor_Eload(chunk, addr));
      $|    Ctypes_By_reference => OK(addr);
      $|    Ctypes_By_copy => OK(addr);
      $|    Ctypes_By_nothing => \{bad_load}
      $|  };
      $|  Ctypes_Bits(sz, sg, pos, width) => cshmgen_make_extract_bitfield(sz, sg, pos, width, addr)
      $|}
    ))
  let bad_store_bits = cshmgen_error("Cshmgen.make_store_bitfield")
  def("cshmgen_make_store_bitfield",
    (
      $|∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ pos : Int, ∀ width : Int, ∀ addr : Csharpminor_expr, ∀ v : Csharpminor_expr,
      $|cshmgen_make_store_bitfield(sz, sg, pos, width, addr, v) ==
      $|  (if \{bounds} {
      $|    ((amount : Int) =>
      $|      ((mask : Word[32]) => OK(Csharpminor_Sstore(cop_chunk_for_carrier(sz), addr,
      $|        Csharpminor_Ebinop(Cminor_Oor,
      $|          Csharpminor_Ebinop(Cminor_Oand,
      $|            Csharpminor_Ebinop(Cminor_Oshl, v, cshmgen_make_intconst(integers_repr(amount))),
      $|            cshmgen_make_intconst(mask)),
      $|          Csharpminor_Ebinop(Cminor_Oand, Csharpminor_Eload(cop_chunk_for_carrier(sz), addr),
      $|            cshmgen_make_intconst(integers_not(mask)))))))
      $|        (integers_shl(integers_repr(two_p(width) - int_of_num(1)), integers_repr(amount))))
      $|      (cop_first_bit(sz, pos, width))
      $|  } else { \{bad_store_bits} })
    ))
  def("cshmgen_make_memcpy",
    (
      #|∀ ce : Ctypes_composite_env, ∀ dst : Csharpminor_expr, ∀ src : Csharpminor_expr, ∀ ty : Ctypes_type,
      #|cshmgen_make_memcpy(ce, dst, src, ty) ==
      #|  bind(cshmgen_sizeof(ce, ty), (sz : Int) =>
      #|    OK(Csharpminor_Sbuiltin(NONE, EF_memcpy(sz, ctypes_alignof_blockcopy(ce, ty)), [dst, src])))
    ))
  let bad_store = cshmgen_error("Cshmgen.make_store")
  def("cshmgen_make_store",
    (
      $|∀ ce : Ctypes_composite_env, ∀ addr : Csharpminor_expr, ∀ ty : Ctypes_type,
      $|∀ bf : Ctypes_bitfield, ∀ rhs : Csharpminor_expr,
      $|cshmgen_make_store(ce, addr, ty, bf, rhs) == match bf {
      $|  Ctypes_Full => match ctypes_access_mode(ty) {
      $|    Ctypes_By_value(chunk) => OK(Csharpminor_Sstore(chunk, addr, rhs));
      $|    Ctypes_By_copy => cshmgen_make_memcpy(ce, addr, rhs, ty);
      $|    other => \{bad_store}
      $|  };
      $|  Ctypes_Bits(sz, sg, pos, width) => cshmgen_make_store_bitfield(sz, sg, pos, width, addr, rhs)
      $|}
    ))
  let bad_field = cshmgen_error("Cshmgen.make_field_access")
  let undef_struct = @lib.coq_string("Undefined struct ")
  let undef_union = @lib.coq_string("Undefined union ")
  def("cshmgen_make_field_access",
    (
      $|∀ ce : Ctypes_composite_env, ∀ ty : Ctypes_type, ∀ f : Positive, ∀ a : Csharpminor_expr,
      $|cshmgen_make_field_access(ce, ty, f, a) ==
      $|  bind2((match ty {
      $|    Ctypes_Tstruct(id, att) => match ptree_get(id, ce) {
      $|      NONE => Error([MSG(\{undef_struct}), CTX(id)]);
      $|      SOME(co) => ctypes_field_offset(ce, f, ctypes_co_members(co))
      $|    };
      $|    Ctypes_Tunion(id, att) => match ptree_get(id, ce) {
      $|      NONE => Error([MSG(\{undef_union}), CTX(id)]);
      $|      SOME(co) => ctypes_union_field_offset(ce, f, ctypes_co_members(co))
      $|    };
      $|    other => \{bad_field}
      $|  }), (ofs : Int) => (bf : Ctypes_bitfield) =>
      $|    OK(((if archi_ptr64
      $|      { Csharpminor_Ebinop(Cminor_Oaddl, a, cshmgen_make_longconst(integers_repr(ofs))) }
      $|      else { Csharpminor_Ebinop(Cminor_Oadd, a, cshmgen_make_intconst(integers_repr(ofs))) }), bf)))
    ))
}

///|
fn define_cshmgen_operators() -> Unit raise {
  def("cshmgen_transl_unop",
    (
      #|∀ op : Cop_unary_operation, ∀ a : Csharpminor_expr, ∀ ta : Ctypes_type,
      #|cshmgen_transl_unop(op, a, ta) == match op {
      #|  Cop_Onotbool => cshmgen_make_notbool(a, ta);
      #|  Cop_Onotint => cshmgen_make_notint(a, ta);
      #|  Cop_Oneg => cshmgen_make_neg(a, ta);
      #|  Cop_Oabsfloat => cshmgen_make_absfloat(a, ta)
      #|}
    ))
  def("cshmgen_transl_binop",
    (
      #|∀ ce : Ctypes_composite_env, ∀ op : Cop_binary_operation,
      #|∀ a : Csharpminor_expr, ∀ ta : Ctypes_type, ∀ b : Csharpminor_expr, ∀ tb : Ctypes_type,
      #|cshmgen_transl_binop(ce, op, a, ta, b, tb) == match op {
      #|  Cop_Oadd => cshmgen_make_add(ce, a, ta, b, tb);
      #|  Cop_Osub => cshmgen_make_sub(ce, a, ta, b, tb);
      #|  Cop_Omul => cshmgen_make_mul(a, ta, b, tb);
      #|  Cop_Odiv => cshmgen_make_div(a, ta, b, tb);
      #|  Cop_Omod => cshmgen_make_mod(a, ta, b, tb);
      #|  Cop_Oand => cshmgen_make_and(a, ta, b, tb);
      #|  Cop_Oor => cshmgen_make_or(a, ta, b, tb);
      #|  Cop_Oxor => cshmgen_make_xor(a, ta, b, tb);
      #|  Cop_Oshl => cshmgen_make_shl(a, ta, b, tb);
      #|  Cop_Oshr => cshmgen_make_shr(a, ta, b, tb);
      #|  Cop_Oeq => cshmgen_make_cmp(Ceq, a, ta, b, tb);
      #|  Cop_One => cshmgen_make_cmp(Cne, a, ta, b, tb);
      #|  Cop_Olt => cshmgen_make_cmp(Clt, a, ta, b, tb);
      #|  Cop_Ogt => cshmgen_make_cmp(Cgt, a, ta, b, tb);
      #|  Cop_Ole => cshmgen_make_cmp(Cle, a, ta, b, tb);
      #|  Cop_Oge => cshmgen_make_cmp(Cge, a, ta, b, tb)
      #|}
    ))
}

///|
#callsite(autofill(loc))
fn cshmgen_rec_def(name : String, recursion : @kernel.Thm, statement : String, loc~ : SourceLoc) -> Unit raise {
  let equations = @recursion.new_recursive_definition(recursion)(@common.tm(statement)) catch {
    e => raise Failure("compcert/backend: defining " + name + ": " + e.to_string())
  }
  record(name, equations, "definition", loc~)
}

///|
fn define_cshmgen_expressions() -> Unit raise {
  let bad_lval = cshmgen_error("Cshmgen.transl_lvalue")
  let bad_addr = cshmgen_error("Cshmgen.transl_expr: addrof bitfield")
  let expr_res = "Res[Csharpminor_expr]"
  let lval_res = "Res[(Csharpminor_expr, Ctypes_bitfield)]"
  let clauses = [
    ("Econst_int(int_word, ty)", "OK(cshmgen_make_intconst(int_word))", bad_lval),
    ("Econst_float(float_word, ty)", "OK(cshmgen_make_floatconst(float_word))", bad_lval),
    ("Econst_single(single_word, ty)", "OK(cshmgen_make_singleconst(single_word))", bad_lval),
    ("Econst_long(long_word, ty)", "OK(cshmgen_make_longconst(long_word))", bad_lval),
    ("Evar(id, ty)", "cshmgen_make_load(Csharpminor_Eaddrof(id), ty, Ctypes_Full)",
      "OK((Csharpminor_Eaddrof(id), Ctypes_Full))"),
    ("Etempvar(id, ty)", "OK(Csharpminor_Evar(id))", bad_lval),
    ("Ederef(b, ty)",
      (
        #|bind(FST(cshmgen_transl_expr_pair(ce, b)), (tb : Csharpminor_expr) =>
        #|  cshmgen_make_load(tb, ty, Ctypes_Full))
      ),
      (
        #|bind(FST(cshmgen_transl_expr_pair(ce, b)), (tb : Csharpminor_expr) =>
        #|  OK((tb, Ctypes_Full)))
      )),
    ("Eaddrof(b, ty)",
      (
        $|bind2(SND(cshmgen_transl_expr_pair(ce, b)), (tb : Csharpminor_expr) => (bf : Ctypes_bitfield) =>
        $|  match bf { Ctypes_Full => OK(tb); other => \{bad_addr} })
      ), bad_lval),
    ("Eunop(uop, b, ty)",
      (
        #|bind(FST(cshmgen_transl_expr_pair(ce, b)), (tb : Csharpminor_expr) =>
        #|  cshmgen_transl_unop(uop, tb, clight_typeof(b)))
      ), bad_lval),
    ("Ebinop(bop, b, c, ty)",
      (
        #|bind(FST(cshmgen_transl_expr_pair(ce, b)), (tb : Csharpminor_expr) =>
        #|bind(FST(cshmgen_transl_expr_pair(ce, c)), (tc : Csharpminor_expr) =>
        #|  cshmgen_transl_binop(ce, bop, tb, clight_typeof(b), tc, clight_typeof(c))))
      ), bad_lval),
    ("Ecast(b, ty)",
      (
        #|bind(FST(cshmgen_transl_expr_pair(ce, b)), (tb : Csharpminor_expr) =>
        #|  cshmgen_make_cast(clight_typeof(b), ty, tb))
      ), bad_lval),
    ("Efield(b, i, ty)",
      (
        #|bind(FST(cshmgen_transl_expr_pair(ce, b)), (tb : Csharpminor_expr) =>
        #|bind2(cshmgen_make_field_access(ce, clight_typeof(b), i, tb),
        #|      (addr : Csharpminor_expr) => (bf : Ctypes_bitfield) =>
        #|  cshmgen_make_load(addr, ty, bf)))
      ),
      (
        #|bind(FST(cshmgen_transl_expr_pair(ce, b)), (tb : Csharpminor_expr) =>
        #|  cshmgen_make_field_access(ce, clight_typeof(b), i, tb))
      )),
    ("Esizeof(t, ty)", "bind(cshmgen_sizeof(ce, t), (sz : Int) => OK(cshmgen_make_ptrofsconst(sz)))", bad_lval),
    ("Ealignof(t, ty)", "bind(cshmgen_alignof(ce, t), (al : Int) => OK(cshmgen_make_ptrofsconst(al)))", bad_lval),
  ]
  let recursion =
    "(cshmgen_transl_expr_pair : (Ctypes_composite_env, Clight_expr) -> (\{expr_res}, \{lval_res}))"
  cshmgen_rec_def("cshmgen_transl_expr_pair", thm("clight_expr_recursion"), clauses.mapi((i, row) => {
    let (pattern, expr, lval) = row
    let name = if i == 0 { recursion } else { "cshmgen_transl_expr_pair" }
    "\{name}(ce, Clight_\{pattern}) == ((\{expr} : \{expr_res}), (\{lval} : \{lval_res}))"
  }).join(" && "))
  def("cshmgen_transl_expr",
    "∀ ce : Ctypes_composite_env, ∀ a : Clight_expr, cshmgen_transl_expr(ce, a) == FST(cshmgen_transl_expr_pair(ce, a))")
  def("cshmgen_transl_lvalue",
    "∀ ce : Ctypes_composite_env, ∀ a : Clight_expr, cshmgen_transl_lvalue(ce, a) == SND(cshmgen_transl_expr_pair(ce, a))")
  let arity_error = cshmgen_error("Cshmgen.transl_arglist: arity mismatch")
  let convert = (ty : String, tail_types : String) =>
    (
      $|bind(cshmgen_transl_expr(ce, a1), (ta1 : Csharpminor_expr) =>
      $|bind(cshmgen_make_cast(clight_typeof(a1), \{ty}, ta1), (ta1' : Csharpminor_expr) =>
      $|bind(cshmgen_transl_arglist(ce, a2, \{tail_types}), (ta2 : List[Csharpminor_expr]) =>
      $|  OK(CONS(ta1', ta2)))))
    )
  cshmgen_rec_def("cshmgen_transl_arglist", @ind_types.thm("list_RECURSION"),
    (
      $|(cshmgen_transl_arglist : (Ctypes_composite_env, List[Clight_expr], List[Ctypes_type]) -> Res[List[Csharpminor_expr]])(ce, NIL, tyl) ==
      $|  (match tyl { NIL => OK(NIL); CONS(t, ts) => \{arity_error} }) &&
      $|cshmgen_transl_arglist(ce, CONS(a1, a2), tyl) ==
      $|  (match tyl {
      $|    NIL => \{convert("ctypes_default_argument_conversion(clight_typeof(a1))", "NIL")};
      $|    CONS(ty1, ty2) => \{convert("ty1", "ty2")}
      $|  })
    ))
  cshmgen_rec_def("cshmgen_typlist_of_arglist", @ind_types.thm("list_RECURSION"),
    (
      #|(cshmgen_typlist_of_arglist : (List[Clight_expr], List[Ctypes_type]) -> List[Xtype])(NIL, tyl) == NIL &&
      #|cshmgen_typlist_of_arglist(CONS(a1, a2), tyl) ==
      #|  (match tyl {
      #|    NIL => CONS(ctypes_argtype_of_type(ctypes_default_argument_conversion(clight_typeof(a1))), cshmgen_typlist_of_arglist(a2, NIL));
      #|    CONS(ty1, ty2) => CONS(ctypes_argtype_of_type(ty1), cshmgen_typlist_of_arglist(a2, ty2))
      #|  })
    ))
}

///|
fn define_cshmgen_statements() -> Unit raise {
  def("cshmgen_make_normalization",
    (
      #|∀ t : Ctypes_type, ∀ a : Csharpminor_expr, cshmgen_make_normalization(t, a) == match t {
      #|  Ctypes_Tint(Ctypes_IBool, sg, attr) => Csharpminor_Eunop(Cminor_Ocast8unsigned, a);
      #|  Ctypes_Tint(Ctypes_I8, Ctypes_Signed, attr) => Csharpminor_Eunop(Cminor_Ocast8signed, a);
      #|  Ctypes_Tint(Ctypes_I8, Ctypes_Unsigned, attr) => Csharpminor_Eunop(Cminor_Ocast8unsigned, a);
      #|  Ctypes_Tint(Ctypes_I16, Ctypes_Signed, attr) => Csharpminor_Eunop(Cminor_Ocast16signed, a);
      #|  Ctypes_Tint(Ctypes_I16, Ctypes_Unsigned, attr) => Csharpminor_Eunop(Cminor_Ocast16unsigned, a);
      #|  other => a
      #|}
    ))
  def("cshmgen_make_funcall",
    (
      #|∀ x : Option[Positive], ∀ tres : Ctypes_type, ∀ sg : Signature, ∀ fnexp : Csharpminor_expr, ∀ args : List[Csharpminor_expr],
      #|cshmgen_make_funcall(x, tres, sg, fnexp, args) ==
      #|  (match x {
      #|    SOME(id) => if return_value_needs_normalization(sig_res(sg)) {
      #|      Csharpminor_Sseq(Csharpminor_Scall(x, sg, fnexp, args),
      #|        Csharpminor_Sset(id, cshmgen_make_normalization(tres, Csharpminor_Evar(id))))
      #|    } else { Csharpminor_Scall(x, sg, fnexp, args) };
      #|    NONE => Csharpminor_Scall(x, sg, fnexp, args)
      #|  })
    ))
  let bad_call = cshmgen_error("Cshmgen.transl_stmt(call)")
  let bad_switch = cshmgen_error("Cshmgen.transl_stmt(switch)")
  let stmt = (
    $|(cshmgen_transl_statement : (Ctypes_composite_env, Ctypes_type, Num, Num, Clight_statement) -> Res[Csharpminor_stmt])
    $|  (ce, tyret, nbrk, ncnt, Clight_Sskip) == OK(Csharpminor_Sskip) &&
    $|cshmgen_transl_statement(ce, tyret, nbrk, ncnt, Clight_Sassign(b, c)) ==
    $|  bind2(cshmgen_transl_lvalue(ce, b), (tb : Csharpminor_expr) => (bf : Ctypes_bitfield) =>
    $|  bind(cshmgen_transl_expr(ce, c), (tc : Csharpminor_expr) =>
    $|  bind(cshmgen_make_cast(clight_typeof(c), clight_typeof(b), tc), (tc' : Csharpminor_expr) =>
    $|    cshmgen_make_store(ce, tb, clight_typeof(b), bf, tc')))) &&
    $|cshmgen_transl_statement(ce, tyret, nbrk, ncnt, Clight_Sset(id, b)) ==
    $|  bind(cshmgen_transl_expr(ce, b), (tb : Csharpminor_expr) => OK(Csharpminor_Sset(id, tb))) &&
    $|cshmgen_transl_statement(ce, tyret, nbrk, ncnt, Clight_Scall(x, b, cl)) ==
    $|  (match cop_classify_fun(clight_typeof(b)) {
    $|    Cop_fun_case_f(args, res, cconv) =>
    $|      bind(cshmgen_transl_expr(ce, b), (tb : Csharpminor_expr) =>
    $|      bind(cshmgen_transl_arglist(ce, cl, args), (tcl : List[Csharpminor_expr]) =>
    $|        OK(cshmgen_make_funcall(x, res, Mksignature(cshmgen_typlist_of_arglist(cl, args),
    $|          ctypes_rettype_of_type(res), cconv), tb, tcl))));
    $|    other => \{bad_call}
    $|  }) &&
    $|cshmgen_transl_statement(ce, tyret, nbrk, ncnt, Clight_Sbuiltin(x, ef, tyargs, bl)) ==
    $|  bind(cshmgen_transl_arglist(ce, bl, tyargs), (tbl : List[Csharpminor_expr]) =>
    $|    OK(Csharpminor_Sbuiltin(x, ef, tbl))) &&
    $|cshmgen_transl_statement(ce, tyret, nbrk, ncnt, Clight_Ssequence(s1, s2)) ==
    $|  bind(cshmgen_transl_statement(ce, tyret, nbrk, ncnt, s1), (ts1 : Csharpminor_stmt) =>
    $|  bind(cshmgen_transl_statement(ce, tyret, nbrk, ncnt, s2), (ts2 : Csharpminor_stmt) =>
    $|    OK(Csharpminor_Sseq(ts1, ts2)))) &&
    $|cshmgen_transl_statement(ce, tyret, nbrk, ncnt, Clight_Sifthenelse(e, s1, s2)) ==
    $|  bind(cshmgen_transl_expr(ce, e), (te : Csharpminor_expr) =>
    $|  bind(cshmgen_transl_statement(ce, tyret, nbrk, ncnt, s1), (ts1 : Csharpminor_stmt) =>
    $|  bind(cshmgen_transl_statement(ce, tyret, nbrk, ncnt, s2), (ts2 : Csharpminor_stmt) =>
    $|    OK(Csharpminor_Sifthenelse(cshmgen_make_boolean(te, clight_typeof(e)), ts1, ts2))))) &&
    $|cshmgen_transl_statement(ce, tyret, nbrk, ncnt, Clight_Sloop(s1, s2)) ==
    $|  bind(cshmgen_transl_statement(ce, tyret, 1, 0, s1), (ts1 : Csharpminor_stmt) =>
    $|  bind(cshmgen_transl_statement(ce, tyret, 0, SUC(ncnt), s2), (ts2 : Csharpminor_stmt) =>
    $|    OK(Csharpminor_Sblock(Csharpminor_Sloop(Csharpminor_Sseq(Csharpminor_Sblock(ts1), ts2)))))) &&
    $|cshmgen_transl_statement(ce, tyret, nbrk, ncnt, Clight_Sbreak) == OK(Csharpminor_Sexit(nbrk)) &&
    $|cshmgen_transl_statement(ce, tyret, nbrk, ncnt, Clight_Scontinue) == OK(Csharpminor_Sexit(ncnt)) &&
    $|cshmgen_transl_statement(ce, tyret, nbrk, ncnt, Clight_Sreturn(ret)) ==
    $|  (match ret {
    $|    NONE => OK(Csharpminor_Sreturn(NONE));
    $|    SOME(e) =>
    $|      bind(cshmgen_transl_expr(ce, e), (te : Csharpminor_expr) =>
    $|      bind(cshmgen_make_cast(clight_typeof(e), tyret, te), (te' : Csharpminor_expr) =>
    $|        OK(Csharpminor_Sreturn(SOME(te')))))
    $|  }) &&
    $|cshmgen_transl_statement(ce, tyret, nbrk, ncnt, Clight_Sswitch(a, sl)) ==
    $|  bind(cshmgen_transl_expr(ce, a), (ta : Csharpminor_expr) =>
    $|  bind(cshmgen_transl_lbl_stmt(ce, tyret, 0, SUC(ncnt), sl), (tsl : Csharpminor_lbl_stmt) =>
    $|    match cop_classify_switch(clight_typeof(a)) {
    $|      Cop_switch_case_i => OK(Csharpminor_Sblock(Csharpminor_Sswitch(F, ta, tsl)));
    $|      Cop_switch_case_l => OK(Csharpminor_Sblock(Csharpminor_Sswitch(T, ta, tsl)));
    $|      Cop_switch_default => \{bad_switch}
    $|    })) &&
    $|cshmgen_transl_statement(ce, tyret, nbrk, ncnt, Clight_Slabel(lbl, s)) ==
    $|  bind(cshmgen_transl_statement(ce, tyret, nbrk, ncnt, s), (ts : Csharpminor_stmt) =>
    $|    OK(Csharpminor_Slabel(lbl, ts))) &&
    $|cshmgen_transl_statement(ce, tyret, nbrk, ncnt, Clight_Sgoto(lbl)) == OK(Csharpminor_Sgoto(lbl))
  )
  let labels = (
    #|(cshmgen_transl_lbl_stmt : (Ctypes_composite_env, Ctypes_type, Num, Num, Clight_labeled_statements) -> Res[Csharpminor_lbl_stmt])
    #|  (ce, tyret, nbrk, ncnt, Clight_LSnil) == OK(Csharpminor_LSnil) &&
    #|cshmgen_transl_lbl_stmt(ce, tyret, nbrk, ncnt, Clight_LScons(n, s, sl)) ==
    #|  bind(cshmgen_transl_statement(ce, tyret, nbrk, ncnt, s), (ts : Csharpminor_stmt) =>
    #|  bind(cshmgen_transl_lbl_stmt(ce, tyret, nbrk, ncnt, sl), (tsl : Csharpminor_lbl_stmt) =>
    #|    OK(Csharpminor_LScons(n, ts, tsl))))
  )
  let recursion = thm("clight_statement_recursion")
  let equations = @recursion.new_recursive_definition(recursion)(@common.tm(stmt + " && " + labels)) catch {
    e => raise Failure("compcert/backend: cshmgen statement translation: " + e.to_string())
  }
  record_cminorsel_clauses(equations, [
    ("cshmgen_transl_statement", 14),
    ("cshmgen_transl_lbl_stmt", 2),
  ], "definition")
}

///|
fn define_cshmgen_program() -> Unit raise {
  def("cshmgen_transl_var",
    (
      #|∀ ce : Ctypes_composite_env, ∀ v : (Positive, Ctypes_type),
      #|cshmgen_transl_var(ce, v) == bind(cshmgen_sizeof(ce, SND(v)), (sz : Int) => OK((FST(v), sz)))
    ))
  def("cshmgen_signature_of_function",
    (
      #|∀ f : Clight_function,
      #|cshmgen_signature_of_function(f) == Mksignature(MAP(ctypes_argtype_of_type, MAP(SND, clight_fn_params(f))),
      #|  ctypes_rettype_of_type(clight_fn_return(f)), clight_fn_callconv(f))
    ))
  def("cshmgen_transl_function",
    (
      #|∀ ce : Ctypes_composite_env, ∀ f : Clight_function,
      #|cshmgen_transl_function(ce, f) ==
      #|  bind(cshmgen_transl_statement(ce, clight_fn_return(f), 1, 0, clight_fn_body(f)), (tbody : Csharpminor_stmt) =>
      #|  bind(mmap(cshmgen_transl_var(ce), clight_fn_vars(f)), (tvars : List[(Positive, Int)]) =>
      #|    OK(Csharpminor_Mkfunction(cshmgen_signature_of_function(f), MAP(FST, clight_fn_params(f)),
      #|      tvars, MAP(FST, clight_fn_temps(f)), tbody))))
    ))
  let wrong_sig = cshmgen_error("Cshmgen.transl_fundef: wrong external signature")
  def("cshmgen_transl_fundef",
    (
      $|∀ ce : Ctypes_composite_env, ∀ id : Positive, ∀ f : Clight_fundef,
      $|cshmgen_transl_fundef(ce, id, f) == match f {
      $|  Ctypes_Internal(g) => bind(cshmgen_transl_function(ce, g), (tg : Csharpminor_function) => OK(Internal(tg)));
      $|  Ctypes_External(ef, args, res, cconv) =>
      $|    if ef_sig(ef) == ctypes_signature_of_type(args, res, cconv) {
      $|      OK(External(ef))
      $|    } else { \{wrong_sig} }
      $|}
    ))
  def("cshmgen_transl_globvar",
    "∀ id : Positive, ∀ ty : Ctypes_type, cshmgen_transl_globvar(id, ty) == OK((one : Unit))")
  def("cshmgen_transl_program",
    (
      #|∀ p : Clight_program, cshmgen_transl_program(p) ==
      #|  transform_partial_program2(cshmgen_transl_fundef(ctypes_prog_comp_env(p)), cshmgen_transl_globvar,
      #|    ctypes_program_of_program(p))
    ))
}

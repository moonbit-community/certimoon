// CompCert's cfrontend/Cop.v (v3.18), through line 1143 and the cast
// results used by Cshmgenproof.
//
// Original: Xavier Leroy, INRIA Paris-Rocquencourt. Copyright Institut
// National de Recherche en Informatique et en Automatique. Distributed
// under the GNU Lesser General Public License, version 2.1 or later (and,
// by CompCert, under the INRIA Non-Commercial License Agreement).
//
// HOL constructors are global. Operators, Incr/Decr and every classifier
// case have a Cop_ prefix, avoiding collisions with the backend's Op.
// Other declarations use cop_. Each bit-field relation's single Coq
// constructor is represented by the HOL introduction theorem (_rules).
// Tuple matches use variable patterns for Coq's wildcards and separate
// arms for or-patterns. Equality uses HOL equality in place of the Coq
// decision procedures. Coq let bindings are applications of HOL lambdas.
// The port keeps the Archi conditionals and the original argument order.
// Int, Int64 and Ptrofs share the existing polymorphic Integers operations
// at their respective widths. Signed bounds are written as powers of two,
// as in lib/integers.mbt.
//
// cop_casted.mbt ports val_casted, cast_int_int_idem, cast_val_is_casted
// and val_casted_has_argtype. The case-split and match-reduction tactics
// implement the case inversions of Coq's DestructCases.
//
// Remaining results from line 1146 onward, deferred:
// - GENERIC_INJECTION: val_inject_vtrue, val_inject_vfalse,
//   val_inject_of_bool, val_inject_vptrofs, sem_cast_inj, bool_val_inj,
//   sem_unary_operation_inj, optval_self_injects, sem_binarith_inject,
//   sem_shift_inject, sem_cmp_ptr_inj, sem_cmp_inj, sem_binary_operation_inj.
// - The following injection and Boolean lemmas: sem_cast_inject,
//   sem_unary_operation_inject, sem_binary_operation_inject, bool_val_inject,
//   cast_bool_bool_val and notbool_bool_val.
// - cast_val_casted, cast_idempotent and val_casted_has_type.
// - Module ArithConv: int_type, arith_type, eq_int_type, is_unsigned,
//   unsigned_type, int_sizeof, rank, integer_promotion,
//   usual_arithmetic_conversion, proj_type, typeconv_integer_promotion
//   and classify_binarith_arithmetic_conversion.

///|
fn define_cop_syntax() -> Unit raise {
  datatype(
    "cop_unary_operation",
    "enum Cop_unary_operation { Cop_Onotbool; Cop_Onotint; Cop_Oneg; Cop_Oabsfloat }",
  )
  datatype(
    "cop_binary_operation",
    (
      #|enum Cop_binary_operation {
      #|  Cop_Oadd; Cop_Osub; Cop_Omul; Cop_Odiv; Cop_Omod;
      #|  Cop_Oand; Cop_Oor; Cop_Oxor; Cop_Oshl; Cop_Oshr;
      #|  Cop_Oeq; Cop_One; Cop_Olt; Cop_Ogt; Cop_Ole; Cop_Oge
      #|}
    ),
  )
  datatype("cop_incr_or_decr", "enum Cop_incr_or_decr { Cop_Incr; Cop_Decr }")
}

///|
fn define_cop_casts() -> Unit raise {
  datatype(
    "cop_classify_cast_cases",
    (
      #|enum Cop_classify_cast_cases {
      #|  Cop_cast_case_pointer;
      #|  Cop_cast_case_i2i(Ctypes_intsize, Ctypes_signedness);
      #|  Cop_cast_case_f2f; Cop_cast_case_s2s; Cop_cast_case_f2s; Cop_cast_case_s2f;
      #|  Cop_cast_case_i2f(Ctypes_signedness); Cop_cast_case_i2s(Ctypes_signedness);
      #|  Cop_cast_case_f2i(Ctypes_intsize, Ctypes_signedness);
      #|  Cop_cast_case_s2i(Ctypes_intsize, Ctypes_signedness);
      #|  Cop_cast_case_l2l; Cop_cast_case_i2l(Ctypes_signedness);
      #|  Cop_cast_case_l2i(Ctypes_intsize, Ctypes_signedness);
      #|  Cop_cast_case_l2f(Ctypes_signedness); Cop_cast_case_l2s(Ctypes_signedness);
      #|  Cop_cast_case_f2l(Ctypes_signedness); Cop_cast_case_s2l(Ctypes_signedness);
      #|  Cop_cast_case_i2bool; Cop_cast_case_l2bool; Cop_cast_case_f2bool; Cop_cast_case_s2bool;
      #|  Cop_cast_case_struct(Positive, Positive); Cop_cast_case_union(Positive, Positive);
      #|  Cop_cast_case_void; Cop_cast_case_default
      #|}
    ),
  )
  let pointer_to_int =
    #|if archi_ptr64 {
    #|  if sz2 == Ctypes_IBool { Cop_cast_case_l2bool } else { Cop_cast_case_l2i(sz2, si2) }
    #|} else {
    #|  match sz2 {
    #|    Ctypes_IBool => Cop_cast_case_i2bool;
    #|    Ctypes_I32 => Cop_cast_case_pointer;
    #|    other_size => Cop_cast_case_i2i(sz2, si2)
    #|  }
    #|}
  let pointer_to_long = "if archi_ptr64 { Cop_cast_case_pointer } else { Cop_cast_case_i2l(si2) }"
  def(
    "cop_classify_cast",
    (
      $|∀ tfrom : Ctypes_type, ∀ tto : Ctypes_type,
      $|cop_classify_cast(tfrom, tto) == match (tto, tfrom) {
      $|  (Ctypes_Tvoid, src) => Cop_cast_case_void;
      $|  (Ctypes_Tint(sz2, si2, a2), Ctypes_Tint(sz1, si1, a1)) =>
      $|    match sz2 {
      $|      Ctypes_IBool => Cop_cast_case_i2bool;
      $|      Ctypes_I32 => if archi_ptr64 { Cop_cast_case_i2i(sz2, si2) } else { Cop_cast_case_pointer };
      $|      other_size => Cop_cast_case_i2i(sz2, si2)
      $|    };
      $|  (Ctypes_Tint(sz2, si2, a2), Ctypes_Tlong(si1, a1)) =>
      $|    if sz2 == Ctypes_IBool { Cop_cast_case_l2bool } else { Cop_cast_case_l2i(sz2, si2) };
      $|  (Ctypes_Tint(sz2, si2, a2), Ctypes_Tfloat(Ctypes_F64, a1)) =>
      $|    if sz2 == Ctypes_IBool { Cop_cast_case_f2bool } else { Cop_cast_case_f2i(sz2, si2) };
      $|  (Ctypes_Tint(sz2, si2, a2), Ctypes_Tfloat(Ctypes_F32, a1)) =>
      $|    if sz2 == Ctypes_IBool { Cop_cast_case_s2bool } else { Cop_cast_case_s2i(sz2, si2) };
      $|  (Ctypes_Tint(sz2, si2, a2), Ctypes_Tpointer(t, a1)) => \{pointer_to_int};
      $|  (Ctypes_Tint(sz2, si2, a2), Ctypes_Tarray(t, n, a1)) => \{pointer_to_int};
      $|  (Ctypes_Tint(sz2, si2, a2), Ctypes_Tfunction(args, res, cc)) => \{pointer_to_int};
      $|  (Ctypes_Tlong(si2, a2), Ctypes_Tlong(si1, a1)) =>
      $|    if archi_ptr64 { Cop_cast_case_pointer } else { Cop_cast_case_l2l };
      $|  (Ctypes_Tlong(si2, a2), Ctypes_Tint(sz1, si1, a1)) => Cop_cast_case_i2l(si1);
      $|  (Ctypes_Tlong(si2, a2), Ctypes_Tfloat(Ctypes_F64, a1)) => Cop_cast_case_f2l(si2);
      $|  (Ctypes_Tlong(si2, a2), Ctypes_Tfloat(Ctypes_F32, a1)) => Cop_cast_case_s2l(si2);
      $|  (Ctypes_Tlong(si2, a2), Ctypes_Tpointer(t, a1)) => \{pointer_to_long};
      $|  (Ctypes_Tlong(si2, a2), Ctypes_Tarray(t, n, a1)) => \{pointer_to_long};
      $|  (Ctypes_Tlong(si2, a2), Ctypes_Tfunction(args, res, cc)) => \{pointer_to_long};
      $|  (Ctypes_Tfloat(Ctypes_F64, a2), Ctypes_Tint(sz1, si1, a1)) => Cop_cast_case_i2f(si1);
      $|  (Ctypes_Tfloat(Ctypes_F32, a2), Ctypes_Tint(sz1, si1, a1)) => Cop_cast_case_i2s(si1);
      $|  (Ctypes_Tfloat(Ctypes_F64, a2), Ctypes_Tlong(si1, a1)) => Cop_cast_case_l2f(si1);
      $|  (Ctypes_Tfloat(Ctypes_F32, a2), Ctypes_Tlong(si1, a1)) => Cop_cast_case_l2s(si1);
      $|  (Ctypes_Tfloat(Ctypes_F64, a2), Ctypes_Tfloat(Ctypes_F64, a1)) => Cop_cast_case_f2f;
      $|  (Ctypes_Tfloat(Ctypes_F32, a2), Ctypes_Tfloat(Ctypes_F32, a1)) => Cop_cast_case_s2s;
      $|  (Ctypes_Tfloat(Ctypes_F64, a2), Ctypes_Tfloat(Ctypes_F32, a1)) => Cop_cast_case_s2f;
      $|  (Ctypes_Tfloat(Ctypes_F32, a2), Ctypes_Tfloat(Ctypes_F64, a1)) => Cop_cast_case_f2s;
      $|  (Ctypes_Tpointer(t2, a2), Ctypes_Tint(sz1, si1, a1)) =>
      $|    if archi_ptr64 { Cop_cast_case_i2l(si1) } else { Cop_cast_case_pointer };
      $|  (Ctypes_Tpointer(t2, a2), Ctypes_Tlong(si1, a1)) =>
      $|    if archi_ptr64 { Cop_cast_case_pointer } else { Cop_cast_case_l2i(Ctypes_I32, Ctypes_Unsigned) };
      $|  (Ctypes_Tpointer(t2, a2), Ctypes_Tpointer(t1, a1)) => Cop_cast_case_pointer;
      $|  (Ctypes_Tpointer(t2, a2), Ctypes_Tarray(t1, n, a1)) => Cop_cast_case_pointer;
      $|  (Ctypes_Tpointer(t2, a2), Ctypes_Tfunction(args, res, cc)) => Cop_cast_case_pointer;
      $|  (Ctypes_Tstruct(id2, a2), Ctypes_Tstruct(id1, a1)) => Cop_cast_case_struct(id1, id2);
      $|  (Ctypes_Tunion(id2, a2), Ctypes_Tunion(id1, a1)) => Cop_cast_case_union(id1, id2);
      $|  (dst, src) => Cop_cast_case_default
      $|}
    ),
  )
  def(
    "cop_cast_int_int",
    (
      #|∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ i : Word[32],
      #|cop_cast_int_int(sz, sg, i) == match (sz, sg) {
      #|  (Ctypes_I8, Ctypes_Signed) => integers_sign_ext(int_of_num(8), i);
      #|  (Ctypes_I8, Ctypes_Unsigned) => integers_zero_ext(int_of_num(8), i);
      #|  (Ctypes_I16, Ctypes_Signed) => integers_sign_ext(int_of_num(16), i);
      #|  (Ctypes_I16, Ctypes_Unsigned) => integers_zero_ext(int_of_num(16), i);
      #|  (Ctypes_I32, s) => i;
      #|  (Ctypes_IBool, s) => if integers_eq(i, integers_zero) { integers_zero } else { integers_one }
      #|}
    ),
  )
  for (name, signed, unsigned) in [
    ("cast_int_float", "float_of_int", "float_of_intu"),
    ("cast_float_int", "float_to_int", "float_to_intu"),
    ("cast_int_single", "float32_of_int", "float32_of_intu"),
    ("cast_single_int", "float32_to_int", "float32_to_intu"),
  ] {
    def("cop_" + name, "cop_\{name}(Ctypes_Signed, x) == \{signed}(x) && cop_\{name}(Ctypes_Unsigned, x) == \{unsigned}(x)")
  }
  def(
    "cop_cast_int_long",
    (
      #|cop_cast_int_long(Ctypes_Signed, (i : Word[32])) == (integers_repr(integers_signed(i)) : Word[64]) &&
      #|cop_cast_int_long(Ctypes_Unsigned, i) == integers_repr(integers_unsigned(i))
    ),
  )
  for (name, signed, unsigned) in [
    ("cast_long_float", "float_of_long", "float_of_longu"),
    ("cast_long_single", "float32_of_long", "float32_of_longu"),
    ("cast_float_long", "float_to_long", "float_to_longu"),
    ("cast_single_long", "float32_to_long", "float32_to_longu"),
  ] {
    def("cop_" + name, "cop_\{name}(Ctypes_Signed, x) == \{signed}(x) && cop_\{name}(Ctypes_Unsigned, x) == \{unsigned}(x)")
  }
  def(
    "cop_sem_cast",
    (
      #|∀ v : Val, ∀ t1 : Ctypes_type, ∀ t2 : Ctypes_type, ∀ m : Mem,
      #|cop_sem_cast(v, t1, t2, m) == match cop_classify_cast(t1, t2) {
      #|  Cop_cast_case_pointer => match v {
      #|    Vptr(b, ofs) => SOME(v);
      #|    Vint(i) => if archi_ptr64 { NONE } else { SOME(v) };
      #|    Vlong(i) => if archi_ptr64 { SOME(v) } else { NONE };
      #|    other => NONE
      #|  };
      #|  Cop_cast_case_i2i(sz, si) => match v {
      #|    Vint(i) => SOME(Vint(cop_cast_int_int(sz, si, i))); other => NONE
      #|  };
      #|  Cop_cast_case_f2f => match v { Vfloat(f) => SOME(Vfloat(f)); other => NONE };
      #|  Cop_cast_case_s2s => match v { Vsingle(f) => SOME(Vsingle(f)); other => NONE };
      #|  Cop_cast_case_s2f => match v { Vsingle(f) => SOME(Vfloat(float_of_single(f))); other => NONE };
      #|  Cop_cast_case_f2s => match v { Vfloat(f) => SOME(Vsingle(float_to_single(f))); other => NONE };
      #|  Cop_cast_case_i2f(si) => match v { Vint(i) => SOME(Vfloat(cop_cast_int_float(si, i))); other => NONE };
      #|  Cop_cast_case_i2s(si) => match v { Vint(i) => SOME(Vsingle(cop_cast_int_single(si, i))); other => NONE };
      #|  Cop_cast_case_f2i(sz, si) => match v {
      #|    Vfloat(f) => match cop_cast_float_int(si, f) {
      #|      SOME(i) => SOME(Vint(cop_cast_int_int(sz, si, i))); NONE => NONE
      #|    };
      #|    other => NONE
      #|  };
      #|  Cop_cast_case_s2i(sz, si) => match v {
      #|    Vsingle(f) => match cop_cast_single_int(si, f) {
      #|      SOME(i) => SOME(Vint(cop_cast_int_int(sz, si, i))); NONE => NONE
      #|    };
      #|    other => NONE
      #|  };
      #|  Cop_cast_case_i2bool => match v {
      #|    Vint(n) => SOME(Vint(if integers_eq(n, integers_zero) { integers_zero } else { integers_one }));
      #|    Vptr(b, ofs) => if archi_ptr64 { NONE } else {
      #|      if mem_weak_valid_pointer(m, b, integers_unsigned(ofs)) { SOME(vone) } else { NONE }
      #|    };
      #|    other => NONE
      #|  };
      #|  Cop_cast_case_l2bool => match v {
      #|    Vlong(n) => SOME(Vint(if integers_eq(n, integers_zero) { integers_zero } else { integers_one }));
      #|    Vptr(b, ofs) => if !archi_ptr64 { NONE } else {
      #|      if mem_weak_valid_pointer(m, b, integers_unsigned(ofs)) { SOME(vone) } else { NONE }
      #|    };
      #|    other => NONE
      #|  };
      #|  Cop_cast_case_f2bool => match v {
      #|    Vfloat(f) => SOME(Vint(if float_cmp(Ceq, f, float_zero) { integers_zero } else { integers_one }));
      #|    other => NONE
      #|  };
      #|  Cop_cast_case_s2bool => match v {
      #|    Vsingle(f) => SOME(Vint(if float32_cmp(Ceq, f, float32_zero) { integers_zero } else { integers_one }));
      #|    other => NONE
      #|  };
      #|  Cop_cast_case_l2l => match v { Vlong(n) => SOME(Vlong(n)); other => NONE };
      #|  Cop_cast_case_i2l(si) => match v { Vint(n) => SOME(Vlong(cop_cast_int_long(si, n))); other => NONE };
      #|  Cop_cast_case_l2i(sz, si) => match v {
      #|    Vlong(n) => SOME(Vint(cop_cast_int_int(sz, si, integers_repr(integers_unsigned(n)))));
      #|    other => NONE
      #|  };
      #|  Cop_cast_case_l2f(si) => match v { Vlong(i) => SOME(Vfloat(cop_cast_long_float(si, i))); other => NONE };
      #|  Cop_cast_case_l2s(si) => match v { Vlong(i) => SOME(Vsingle(cop_cast_long_single(si, i))); other => NONE };
      #|  Cop_cast_case_f2l(si) => match v {
      #|    Vfloat(f) => match cop_cast_float_long(si, f) { SOME(i) => SOME(Vlong(i)); NONE => NONE };
      #|    other => NONE
      #|  };
      #|  Cop_cast_case_s2l(si) => match v {
      #|    Vsingle(f) => match cop_cast_single_long(si, f) { SOME(i) => SOME(Vlong(i)); NONE => NONE };
      #|    other => NONE
      #|  };
      #|  Cop_cast_case_struct(id1, id2) => match v {
      #|    Vptr(b, ofs) => if id1 == id2 { SOME(v) } else { NONE }; other => NONE
      #|  };
      #|  Cop_cast_case_union(id1, id2) => match v {
      #|    Vptr(b, ofs) => if id1 == id2 { SOME(v) } else { NONE }; other => NONE
      #|  };
      #|  Cop_cast_case_void => SOME(v);
      #|  Cop_cast_case_default => NONE
      #|}
    ),
  )
}

///|
fn define_cop_unary() -> Unit raise {
  datatype(
    "cop_classify_bool_cases",
    "enum Cop_classify_bool_cases { Cop_bool_case_i; Cop_bool_case_l; Cop_bool_case_f; Cop_bool_case_s; Cop_bool_default }",
  )
  def(
    "cop_classify_bool",
    (
      #|∀ ty : Ctypes_type, cop_classify_bool(ty) == match ctypes_typeconv(ty) {
      #|  Ctypes_Tint(sz, si, a) => Cop_bool_case_i;
      #|  Ctypes_Tpointer(t, a) => if archi_ptr64 { Cop_bool_case_l } else { Cop_bool_case_i };
      #|  Ctypes_Tfloat(Ctypes_F64, a) => Cop_bool_case_f;
      #|  Ctypes_Tfloat(Ctypes_F32, a) => Cop_bool_case_s;
      #|  Ctypes_Tlong(si, a) => Cop_bool_case_l;
      #|  other => Cop_bool_default
      #|}
    ),
  )
  def(
    "cop_bool_val",
    (
      #|∀ v : Val, ∀ t : Ctypes_type, ∀ m : Mem,
      #|cop_bool_val(v, t, m) == match cop_classify_bool(t) {
      #|  Cop_bool_case_i => match v {
      #|    Vint(n) => SOME(!integers_eq(n, integers_zero));
      #|    Vptr(b, ofs) => if archi_ptr64 { NONE } else {
      #|      if mem_weak_valid_pointer(m, b, integers_unsigned(ofs)) { SOME(T) } else { NONE }
      #|    };
      #|    other => NONE
      #|  };
      #|  Cop_bool_case_l => match v {
      #|    Vlong(n) => SOME(!integers_eq(n, integers_zero));
      #|    Vptr(b, ofs) => if !archi_ptr64 { NONE } else {
      #|      if mem_weak_valid_pointer(m, b, integers_unsigned(ofs)) { SOME(T) } else { NONE }
      #|    };
      #|    other => NONE
      #|  };
      #|  Cop_bool_case_f => match v { Vfloat(f) => SOME(!float_cmp(Ceq, f, float_zero)); other => NONE };
      #|  Cop_bool_case_s => match v { Vsingle(f) => SOME(!float32_cmp(Ceq, f, float32_zero)); other => NONE };
      #|  Cop_bool_default => NONE
      #|}
    ),
  )
  def(
    "cop_sem_notbool",
    "∀ v : Val, ∀ ty : Ctypes_type, ∀ m : Mem, cop_sem_notbool(v, ty, m) == option_map((b : Bool) => val_of_bool(!b), cop_bool_val(v, ty, m))",
  )
  datatype(
    "cop_classify_neg_cases",
    (
      #|enum Cop_classify_neg_cases {
      #|  Cop_neg_case_i(Ctypes_signedness); Cop_neg_case_f; Cop_neg_case_s;
      #|  Cop_neg_case_l(Ctypes_signedness); Cop_neg_default
      #|}
    ),
  )
  def(
    "cop_classify_neg",
    (
      #|∀ ty : Ctypes_type, cop_classify_neg(ty) == match ty {
      #|  Ctypes_Tint(Ctypes_I32, Ctypes_Unsigned, a) => Cop_neg_case_i(Ctypes_Unsigned);
      #|  Ctypes_Tint(sz, si, a) => Cop_neg_case_i(Ctypes_Signed);
      #|  Ctypes_Tfloat(Ctypes_F64, a) => Cop_neg_case_f;
      #|  Ctypes_Tfloat(Ctypes_F32, a) => Cop_neg_case_s;
      #|  Ctypes_Tlong(si, a) => Cop_neg_case_l(si);
      #|  other => Cop_neg_default
      #|}
    ),
  )
  def(
    "cop_sem_neg",
    (
      #|∀ v : Val, ∀ ty : Ctypes_type, cop_sem_neg(v, ty) == match cop_classify_neg(ty) {
      #|  Cop_neg_case_i(sg) => match v { Vint(n) => SOME(Vint(integers_neg(n))); other => NONE };
      #|  Cop_neg_case_f => match v { Vfloat(f) => SOME(Vfloat(float_neg(f))); other => NONE };
      #|  Cop_neg_case_s => match v { Vsingle(f) => SOME(Vsingle(float32_neg(f))); other => NONE };
      #|  Cop_neg_case_l(sg) => match v { Vlong(n) => SOME(Vlong(integers_neg(n))); other => NONE };
      #|  Cop_neg_default => NONE
      #|}
    ),
  )
  def(
    "cop_sem_absfloat",
    (
      #|∀ v : Val, ∀ ty : Ctypes_type, cop_sem_absfloat(v, ty) == match cop_classify_neg(ty) {
      #|  Cop_neg_case_i(sg) => match v { Vint(n) => SOME(Vfloat(float_abs(cop_cast_int_float(sg, n)))); other => NONE };
      #|  Cop_neg_case_f => match v { Vfloat(f) => SOME(Vfloat(float_abs(f))); other => NONE };
      #|  Cop_neg_case_s => match v { Vsingle(f) => SOME(Vfloat(float_abs(float_of_single(f)))); other => NONE };
      #|  Cop_neg_case_l(sg) => match v { Vlong(n) => SOME(Vfloat(float_abs(cop_cast_long_float(sg, n)))); other => NONE };
      #|  Cop_neg_default => NONE
      #|}
    ),
  )
  datatype(
    "cop_classify_notint_cases",
    "enum Cop_classify_notint_cases { Cop_notint_case_i(Ctypes_signedness); Cop_notint_case_l(Ctypes_signedness); Cop_notint_default }",
  )
  def(
    "cop_classify_notint",
    (
      #|∀ ty : Ctypes_type, cop_classify_notint(ty) == match ty {
      #|  Ctypes_Tint(Ctypes_I32, Ctypes_Unsigned, a) => Cop_notint_case_i(Ctypes_Unsigned);
      #|  Ctypes_Tint(sz, si, a) => Cop_notint_case_i(Ctypes_Signed);
      #|  Ctypes_Tlong(si, a) => Cop_notint_case_l(si);
      #|  other => Cop_notint_default
      #|}
    ),
  )
  def(
    "cop_sem_notint",
    (
      #|∀ v : Val, ∀ ty : Ctypes_type, cop_sem_notint(v, ty) == match cop_classify_notint(ty) {
      #|  Cop_notint_case_i(sg) => match v { Vint(n) => SOME(Vint(integers_not(n))); other => NONE };
      #|  Cop_notint_case_l(sg) => match v { Vlong(n) => SOME(Vlong(integers_not(n))); other => NONE };
      #|  Cop_notint_default => NONE
      #|}
    ),
  )
}

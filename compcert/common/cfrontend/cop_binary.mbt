// Cop.v, usual arithmetic conversions, pointer arithmetic and shifts.
// See cop.mbt for the license and deferred declarations.

///|
fn define_cop_binarith() -> Unit raise {
  datatype(
    "cop_binarith_cases",
    (
      #|enum Cop_binarith_cases {
      #|  Cop_bin_case_i(Ctypes_signedness); Cop_bin_case_l(Ctypes_signedness);
      #|  Cop_bin_case_f; Cop_bin_case_s; Cop_bin_default
      #|}
    ),
  )
  def(
    "cop_classify_binarith",
    (
      #|∀ ty1 : Ctypes_type, ∀ ty2 : Ctypes_type,
      #|cop_classify_binarith(ty1, ty2) == match (ty1, ty2) {
      #|  (Ctypes_Tint(Ctypes_I32, Ctypes_Unsigned, a1), Ctypes_Tint(sz2, sg2, a2)) => Cop_bin_case_i(Ctypes_Unsigned);
      #|  (Ctypes_Tint(sz1, sg1, a1), Ctypes_Tint(Ctypes_I32, Ctypes_Unsigned, a2)) => Cop_bin_case_i(Ctypes_Unsigned);
      #|  (Ctypes_Tint(sz1, sg1, a1), Ctypes_Tint(sz2, sg2, a2)) => Cop_bin_case_i(Ctypes_Signed);
      #|  (Ctypes_Tlong(Ctypes_Signed, a1), Ctypes_Tlong(Ctypes_Signed, a2)) => Cop_bin_case_l(Ctypes_Signed);
      #|  (Ctypes_Tlong(sg1, a1), Ctypes_Tlong(sg2, a2)) => Cop_bin_case_l(Ctypes_Unsigned);
      #|  (Ctypes_Tlong(sg1, a1), Ctypes_Tint(sz2, sg2, a2)) => Cop_bin_case_l(sg1);
      #|  (Ctypes_Tint(sz1, sg1, a1), Ctypes_Tlong(sg2, a2)) => Cop_bin_case_l(sg2);
      #|  (Ctypes_Tfloat(Ctypes_F32, a1), Ctypes_Tfloat(Ctypes_F32, a2)) => Cop_bin_case_s;
      #|  (Ctypes_Tfloat(sz1, a1), Ctypes_Tfloat(sz2, a2)) => Cop_bin_case_f;
      #|  (Ctypes_Tfloat(Ctypes_F64, a1), Ctypes_Tint(sz2, sg2, a2)) => Cop_bin_case_f;
      #|  (Ctypes_Tfloat(Ctypes_F64, a1), Ctypes_Tlong(sg2, a2)) => Cop_bin_case_f;
      #|  (Ctypes_Tint(sz1, sg1, a1), Ctypes_Tfloat(Ctypes_F64, a2)) => Cop_bin_case_f;
      #|  (Ctypes_Tlong(sg1, a1), Ctypes_Tfloat(Ctypes_F64, a2)) => Cop_bin_case_f;
      #|  (Ctypes_Tfloat(Ctypes_F32, a1), Ctypes_Tint(sz2, sg2, a2)) => Cop_bin_case_s;
      #|  (Ctypes_Tfloat(Ctypes_F32, a1), Ctypes_Tlong(sg2, a2)) => Cop_bin_case_s;
      #|  (Ctypes_Tint(sz1, sg1, a1), Ctypes_Tfloat(Ctypes_F32, a2)) => Cop_bin_case_s;
      #|  (Ctypes_Tlong(sg1, a1), Ctypes_Tfloat(Ctypes_F32, a2)) => Cop_bin_case_s;
      #|  (left, right) => Cop_bin_default
      #|}
    ),
  )
  def(
    "cop_binarith_type",
    (
      #|cop_binarith_type(Cop_bin_case_i(sg)) == Ctypes_Tint(Ctypes_I32, sg, ctypes_noattr) &&
      #|cop_binarith_type(Cop_bin_case_l(sg)) == Ctypes_Tlong(sg, ctypes_noattr) &&
      #|cop_binarith_type(Cop_bin_case_f) == Ctypes_Tfloat(Ctypes_F64, ctypes_noattr) &&
      #|cop_binarith_type(Cop_bin_case_s) == Ctypes_Tfloat(Ctypes_F32, ctypes_noattr) &&
      #|cop_binarith_type(Cop_bin_default) == Ctypes_Tvoid
    ),
  )
  def(
    "cop_sem_binarith",
    (
      #|∀ sem_int : (Ctypes_signedness, Word[32], Word[32]) -> Option[Val],
      #|∀ sem_long : (Ctypes_signedness, Word[64], Word[64]) -> Option[Val],
      #|∀ sem_float : (Word[64], Word[64]) -> Option[Val],
      #|∀ sem_single : (Word[32], Word[32]) -> Option[Val],
      #|∀ v1 : Val, ∀ t1 : Ctypes_type, ∀ v2 : Val, ∀ t2 : Ctypes_type, ∀ m : Mem,
      #|cop_sem_binarith(sem_int, sem_long, sem_float, sem_single, v1, t1, v2, t2, m) ==
      #|  ((c : Cop_binarith_cases) =>
      #|    ((ty : Ctypes_type) =>
      #|      match cop_sem_cast(v1, t1, ty, m) {
      #|        NONE => NONE;
      #|        SOME(w1) => match cop_sem_cast(v2, t2, ty, m) {
      #|          NONE => NONE;
      #|          SOME(w2) => match c {
      #|            Cop_bin_case_i(sg) => match (w1, w2) {
      #|              (Vint(n1), Vint(n2)) => sem_int(sg, n1, n2); (left, right) => NONE
      #|            };
      #|            Cop_bin_case_f => match (w1, w2) {
      #|              (Vfloat(n1), Vfloat(n2)) => sem_float(n1, n2); (left, right) => NONE
      #|            };
      #|            Cop_bin_case_s => match (w1, w2) {
      #|              (Vsingle(n1), Vsingle(n2)) => sem_single(n1, n2); (left, right) => NONE
      #|            };
      #|            Cop_bin_case_l(sg) => match (w1, w2) {
      #|              (Vlong(n1), Vlong(n2)) => sem_long(sg, n1, n2); (left, right) => NONE
      #|            };
      #|            Cop_bin_default => NONE
      #|          }
      #|        }
      #|      }
      #|    )(cop_binarith_type(c))
      #|  )(cop_classify_binarith(t1, t2))
    ),
  )
}

///|
fn define_cop_add_sub() -> Unit raise {
  datatype(
    "cop_classify_add_cases",
    (
      #|enum Cop_classify_add_cases {
      #|  Cop_add_case_pi(Ctypes_type, Ctypes_signedness); Cop_add_case_pl(Ctypes_type);
      #|  Cop_add_case_ip(Ctypes_signedness, Ctypes_type); Cop_add_case_lp(Ctypes_type);
      #|  Cop_add_default
      #|}
    ),
  )
  def(
    "cop_classify_add",
    (
      #|∀ ty1 : Ctypes_type, ∀ ty2 : Ctypes_type,
      #|cop_classify_add(ty1, ty2) == match (ctypes_typeconv(ty1), ctypes_typeconv(ty2)) {
      #|  (Ctypes_Tpointer(ty, a1), Ctypes_Tint(sz, si, a2)) => Cop_add_case_pi(ty, si);
      #|  (Ctypes_Tpointer(ty, a1), Ctypes_Tlong(si, a2)) => Cop_add_case_pl(ty);
      #|  (Ctypes_Tint(sz, si, a1), Ctypes_Tpointer(ty, a2)) => Cop_add_case_ip(si, ty);
      #|  (Ctypes_Tlong(si, a1), Ctypes_Tpointer(ty, a2)) => Cop_add_case_lp(ty);
      #|  (left, right) => Cop_add_default
      #|}
    ),
  )
  def(
    "cop_ptrofs_of_int",
    (
      #|cop_ptrofs_of_int(Ctypes_Signed, n) == ptrofs_of_ints(n) &&
      #|cop_ptrofs_of_int(Ctypes_Unsigned, n) == ptrofs_of_intu(n)
    ),
  )
  def(
    "cop_sem_add_ptr_int",
    (
      #|∀ cenv : Ctypes_composite_env, ∀ ty : Ctypes_type, ∀ si : Ctypes_signedness, ∀ v1 : Val, ∀ v2 : Val,
      #|cop_sem_add_ptr_int(cenv, ty, si, v1, v2) == match (v1, v2) {
      #|  (Vptr(b1, ofs1), Vint(n2)) =>
      #|    SOME(Vptr(b1, integers_add(ofs1, integers_mul(integers_repr(ctypes_sizeof(cenv, ty)), cop_ptrofs_of_int(si, n2)))));
      #|  (Vint(n1), Vint(n2)) =>
      #|    if archi_ptr64 { NONE } else { SOME(Vint(integers_add(n1, integers_mul(integers_repr(ctypes_sizeof(cenv, ty)), n2)))) };
      #|  (Vlong(n1), Vint(n2)) =>
      #|    if archi_ptr64 { SOME(Vlong(integers_add(n1, integers_mul(integers_repr(ctypes_sizeof(cenv, ty)), cop_cast_int_long(si, n2))))) } else { NONE };
      #|  (left, right) => NONE
      #|}
    ),
  )
  def(
    "cop_sem_add_ptr_long",
    (
      #|∀ cenv : Ctypes_composite_env, ∀ ty : Ctypes_type, ∀ v1 : Val, ∀ v2 : Val,
      #|cop_sem_add_ptr_long(cenv, ty, v1, v2) == match (v1, v2) {
      #|  (Vptr(b1, ofs1), Vlong(n2)) =>
      #|    SOME(Vptr(b1, integers_add(ofs1, integers_mul(integers_repr(ctypes_sizeof(cenv, ty)), ptrofs_of_int64(n2)))));
      #|  (Vint(n1), Vlong(n2)) =>
      #|    if archi_ptr64 { NONE } else {
      #|      SOME(Vint(integers_add(n1, integers_mul(integers_repr(ctypes_sizeof(cenv, ty)), integers_repr(integers_unsigned(n2))))))
      #|    };
      #|  (Vlong(n1), Vlong(n2)) =>
      #|    if archi_ptr64 { SOME(Vlong(integers_add(n1, integers_mul(integers_repr(ctypes_sizeof(cenv, ty)), n2)))) } else { NONE };
      #|  (left, right) => NONE
      #|}
    ),
  )
  def(
    "cop_sem_add",
    (
      #|∀ cenv : Ctypes_composite_env, ∀ v1 : Val, ∀ t1 : Ctypes_type, ∀ v2 : Val, ∀ t2 : Ctypes_type, ∀ m : Mem,
      #|cop_sem_add(cenv, v1, t1, v2, t2, m) == match cop_classify_add(t1, t2) {
      #|  Cop_add_case_pi(ty, si) => cop_sem_add_ptr_int(cenv, ty, si, v1, v2);
      #|  Cop_add_case_pl(ty) => cop_sem_add_ptr_long(cenv, ty, v1, v2);
      #|  Cop_add_case_ip(si, ty) => cop_sem_add_ptr_int(cenv, ty, si, v2, v1);
      #|  Cop_add_case_lp(ty) => cop_sem_add_ptr_long(cenv, ty, v2, v1);
      #|  Cop_add_default => cop_sem_binarith(
      #|    sg => n1 => n2 => SOME(Vint(integers_add(n1, n2))),
      #|    sg => n1 => n2 => SOME(Vlong(integers_add(n1, n2))),
      #|    n1 => n2 => SOME(Vfloat(float_add(n1, n2))),
      #|    n1 => n2 => SOME(Vsingle(float32_add(n1, n2))),
      #|    v1, t1, v2, t2, m)
      #|}
    ),
  )
  datatype(
    "cop_classify_sub_cases",
    (
      #|enum Cop_classify_sub_cases {
      #|  Cop_sub_case_pi(Ctypes_type, Ctypes_signedness);
      #|  Cop_sub_case_pp(Ctypes_type); Cop_sub_case_pl(Ctypes_type); Cop_sub_default
      #|}
    ),
  )
  def(
    "cop_classify_sub",
    (
      #|∀ ty1 : Ctypes_type, ∀ ty2 : Ctypes_type,
      #|cop_classify_sub(ty1, ty2) == match (ctypes_typeconv(ty1), ctypes_typeconv(ty2)) {
      #|  (Ctypes_Tpointer(ty, a1), Ctypes_Tint(sz, si, a2)) => Cop_sub_case_pi(ty, si);
      #|  (Ctypes_Tpointer(ty, a1), Ctypes_Tpointer(other_ty, a2)) => Cop_sub_case_pp(ty);
      #|  (Ctypes_Tpointer(ty, a1), Ctypes_Tlong(si, a2)) => Cop_sub_case_pl(ty);
      #|  (left, right) => Cop_sub_default
      #|}
    ),
  )
  def(
    "cop_sem_sub",
    (
      #|∀ cenv : Ctypes_composite_env, ∀ v1 : Val, ∀ t1 : Ctypes_type, ∀ v2 : Val, ∀ t2 : Ctypes_type, ∀ m : Mem,
      #|cop_sem_sub(cenv, v1, t1, v2, t2, m) == match cop_classify_sub(t1, t2) {
      #|  Cop_sub_case_pi(ty, si) => match (v1, v2) {
      #|    (Vptr(b1, ofs1), Vint(n2)) =>
      #|      SOME(Vptr(b1, integers_sub(ofs1, integers_mul(integers_repr(ctypes_sizeof(cenv, ty)), cop_ptrofs_of_int(si, n2)))));
      #|    (Vint(n1), Vint(n2)) =>
      #|      if archi_ptr64 { NONE } else { SOME(Vint(integers_sub(n1, integers_mul(integers_repr(ctypes_sizeof(cenv, ty)), n2)))) };
      #|    (Vlong(n1), Vint(n2)) =>
      #|      if archi_ptr64 { SOME(Vlong(integers_sub(n1, integers_mul(integers_repr(ctypes_sizeof(cenv, ty)), cop_cast_int_long(si, n2))))) } else { NONE };
      #|    (left, right) => NONE
      #|  };
      #|  Cop_sub_case_pl(ty) => match (v1, v2) {
      #|    (Vptr(b1, ofs1), Vlong(n2)) =>
      #|      SOME(Vptr(b1, integers_sub(ofs1, integers_mul(integers_repr(ctypes_sizeof(cenv, ty)), ptrofs_of_int64(n2)))));
      #|    (Vint(n1), Vlong(n2)) =>
      #|      if archi_ptr64 { NONE } else {
      #|        SOME(Vint(integers_sub(n1, integers_mul(integers_repr(ctypes_sizeof(cenv, ty)), integers_repr(integers_unsigned(n2))))))
      #|      };
      #|    (Vlong(n1), Vlong(n2)) =>
      #|      if archi_ptr64 { SOME(Vlong(integers_sub(n1, integers_mul(integers_repr(ctypes_sizeof(cenv, ty)), n2)))) } else { NONE };
      #|    (left, right) => NONE
      #|  };
      #|  Cop_sub_case_pp(ty) => match (v1, v2) {
      #|    (Vptr(b1, ofs1), Vptr(b2, ofs2)) => if b1 == b2 {
      #|      ((sz : Int) => if int_of_num(0) < sz && sz <= zdiv(two_power_nat(64), int_of_num(2)) - int_of_num(1) {
      #|        SOME(vptrofs(integers_divs(integers_sub(ofs1, ofs2), integers_repr(sz))))
      #|      } else { NONE })(ctypes_sizeof(cenv, ty))
      #|    } else { NONE };
      #|    (left, right) => NONE
      #|  };
      #|  Cop_sub_default => cop_sem_binarith(
      #|    sg => n1 => n2 => SOME(Vint(integers_sub(n1, n2))),
      #|    sg => n1 => n2 => SOME(Vlong(integers_sub(n1, n2))),
      #|    n1 => n2 => SOME(Vfloat(float_sub(n1, n2))),
      #|    n1 => n2 => SOME(Vsingle(float32_sub(n1, n2))),
      #|    v1, t1, v2, t2, m)
      #|}
    ),
  )
}

///|
fn define_cop_numeric() -> Unit raise {
  let args = "∀ v1 : Val, ∀ t1 : Ctypes_type, ∀ v2 : Val, ∀ t2 : Ctypes_type, ∀ m : Mem"
  def(
    "cop_sem_mul",
    (
      $|\{args}, cop_sem_mul(v1, t1, v2, t2, m) == cop_sem_binarith(
      $|  sg => n1 => n2 => SOME(Vint(integers_mul(n1, n2))),
      $|  sg => n1 => n2 => SOME(Vlong(integers_mul(n1, n2))),
      $|  n1 => n2 => SOME(Vfloat(float_mul(n1, n2))),
      $|  n1 => n2 => SOME(Vsingle(float32_mul(n1, n2))),
      $|  v1, t1, v2, t2, m)
    ),
  )
  for (op, signed, unsigned, double, single) in [
    ("div", "divs", "divu", "SOME(Vfloat(float_div(n1, n2)))", "SOME(Vsingle(float32_div(n1, n2)))"),
    ("mod", "mods", "modu", "NONE", "NONE"),
  ] {
    let checked = (ctor : String, bits : Int) => (
      $|sg => n1 => n2 => match sg {
      $|  Ctypes_Signed =>
      $|    if integers_eq(n2, integers_zero) ||
      $|       (integers_eq(n1, integers_repr(-zdiv(two_power_nat(\{bits}), int_of_num(2)))) && integers_eq(n2, integers_mone)) {
      $|      NONE
      $|    } else { SOME(\{ctor}(integers_\{signed}(n1, n2))) };
      $|  Ctypes_Unsigned =>
      $|    if integers_eq(n2, integers_zero) { NONE } else { SOME(\{ctor}(integers_\{unsigned}(n1, n2))) }
      $|}
    )
    def(
      "cop_sem_" + op,
      (
        $|\{args}, cop_sem_\{op}(v1, t1, v2, t2, m) == cop_sem_binarith(
        $|  \{checked("Vint", 32)},
        $|  \{checked("Vlong", 64)},
        $|  n1 => n2 => \{double},
        $|  n1 => n2 => \{single},
        $|  v1, t1, v2, t2, m)
      ),
    )
  }
  for op in ["and", "or", "xor"] {
    def(
      "cop_sem_" + op,
      (
        $|\{args}, cop_sem_\{op}(v1, t1, v2, t2, m) == cop_sem_binarith(
        $|  sg => n1 => n2 => SOME(Vint(integers_\{op}(n1, n2))),
        $|  sg => n1 => n2 => SOME(Vlong(integers_\{op}(n1, n2))),
        $|  n1 => n2 => NONE,
        $|  n1 => n2 => NONE,
        $|  v1, t1, v2, t2, m)
      ),
    )
  }
}

///|
fn define_cop_shifts() -> Unit raise {
  datatype(
    "cop_classify_shift_cases",
    (
      #|enum Cop_classify_shift_cases {
      #|  Cop_shift_case_ii(Ctypes_signedness); Cop_shift_case_ll(Ctypes_signedness);
      #|  Cop_shift_case_il(Ctypes_signedness); Cop_shift_case_li(Ctypes_signedness); Cop_shift_default
      #|}
    ),
  )
  def(
    "cop_classify_shift",
    (
      #|∀ ty1 : Ctypes_type, ∀ ty2 : Ctypes_type,
      #|cop_classify_shift(ty1, ty2) == match (ctypes_typeconv(ty1), ctypes_typeconv(ty2)) {
      #|  (Ctypes_Tint(Ctypes_I32, Ctypes_Unsigned, a1), Ctypes_Tint(sz2, sg2, a2)) => Cop_shift_case_ii(Ctypes_Unsigned);
      #|  (Ctypes_Tint(sz1, sg1, a1), Ctypes_Tint(sz2, sg2, a2)) => Cop_shift_case_ii(Ctypes_Signed);
      #|  (Ctypes_Tint(Ctypes_I32, Ctypes_Unsigned, a1), Ctypes_Tlong(sg2, a2)) => Cop_shift_case_il(Ctypes_Unsigned);
      #|  (Ctypes_Tint(sz1, sg1, a1), Ctypes_Tlong(sg2, a2)) => Cop_shift_case_il(Ctypes_Signed);
      #|  (Ctypes_Tlong(sg1, a1), Ctypes_Tint(sz2, sg2, a2)) => Cop_shift_case_li(sg1);
      #|  (Ctypes_Tlong(sg1, a1), Ctypes_Tlong(sg2, a2)) => Cop_shift_case_ll(sg1);
      #|  (left, right) => Cop_shift_default
      #|}
    ),
  )
  def(
    "cop_sem_shift",
    (
      #|∀ sem_int : (Ctypes_signedness, Word[32], Word[32]) -> Word[32],
      #|∀ sem_long : (Ctypes_signedness, Word[64], Word[64]) -> Word[64],
      #|∀ v1 : Val, ∀ t1 : Ctypes_type, ∀ v2 : Val, ∀ t2 : Ctypes_type,
      #|cop_sem_shift(sem_int, sem_long, v1, t1, v2, t2) == match cop_classify_shift(t1, t2) {
      #|  Cop_shift_case_ii(sg) => match (v1, v2) {
      #|    (Vint(n1), Vint(n2)) => if integers_ltu(n2, integers_iwordsize) { SOME(Vint(sem_int(sg, n1, n2))) } else { NONE };
      #|    (left, right) => NONE
      #|  };
      #|  Cop_shift_case_il(sg) => match (v1, v2) {
      #|    (Vint(n1), Vlong(n2)) =>
      #|      if integers_ltu(n2, integers_repr(int_of_num(32))) { SOME(Vint(sem_int(sg, n1, int64_loword(n2)))) } else { NONE };
      #|    (left, right) => NONE
      #|  };
      #|  Cop_shift_case_li(sg) => match (v1, v2) {
      #|    (Vlong(n1), Vint(n2)) =>
      #|      if integers_ltu(n2, int64_iwordsize') { SOME(Vlong(sem_long(sg, n1, integers_repr(integers_unsigned(n2))))) } else { NONE };
      #|    (left, right) => NONE
      #|  };
      #|  Cop_shift_case_ll(sg) => match (v1, v2) {
      #|    (Vlong(n1), Vlong(n2)) => if integers_ltu(n2, integers_iwordsize) { SOME(Vlong(sem_long(sg, n1, n2))) } else { NONE };
      #|    (left, right) => NONE
      #|  };
      #|  Cop_shift_default => NONE
      #|}
    ),
  )
  def(
    "cop_sem_shl",
    (
      #|∀ v1 : Val, ∀ t1 : Ctypes_type, ∀ v2 : Val, ∀ t2 : Ctypes_type,
      #|cop_sem_shl(v1, t1, v2, t2) == cop_sem_shift(
      #|  sg => n1 => n2 => integers_shl(n1, n2),
      #|  sg => n1 => n2 => integers_shl(n1, n2),
      #|  v1, t1, v2, t2)
    ),
  )
  def(
    "cop_sem_shr",
    (
      #|∀ v1 : Val, ∀ t1 : Ctypes_type, ∀ v2 : Val, ∀ t2 : Ctypes_type,
      #|cop_sem_shr(v1, t1, v2, t2) == cop_sem_shift(
      #|  sg => n1 => n2 => match sg { Ctypes_Signed => integers_shr(n1, n2); Ctypes_Unsigned => integers_shru(n1, n2) },
      #|  sg => n1 => n2 => match sg { Ctypes_Signed => integers_shr(n1, n2); Ctypes_Unsigned => integers_shru(n1, n2) },
      #|  v1, t1, v2, t2)
    ),
  )
}

// Cop.v, comparisons, function and switch classification, and dispatch.
// See cop.mbt for the license and deferred declarations.

///|
fn define_cop_comparisons() -> Unit raise {
  datatype(
    "cop_classify_cmp_cases",
    (
      #|enum Cop_classify_cmp_cases {
      #|  Cop_cmp_case_pp; Cop_cmp_case_pi(Ctypes_signedness); Cop_cmp_case_ip(Ctypes_signedness);
      #|  Cop_cmp_case_pl; Cop_cmp_case_lp; Cop_cmp_default
      #|}
    ),
  )
  def(
    "cop_classify_cmp",
    (
      #|∀ ty1 : Ctypes_type, ∀ ty2 : Ctypes_type,
      #|cop_classify_cmp(ty1, ty2) == match (ctypes_typeconv(ty1), ctypes_typeconv(ty2)) {
      #|  (Ctypes_Tpointer(t1, a1), Ctypes_Tpointer(t2, a2)) => Cop_cmp_case_pp;
      #|  (Ctypes_Tpointer(t1, a1), Ctypes_Tint(sz2, si2, a2)) => Cop_cmp_case_pi(si2);
      #|  (Ctypes_Tint(sz1, si1, a1), Ctypes_Tpointer(t2, a2)) => Cop_cmp_case_ip(si1);
      #|  (Ctypes_Tpointer(t1, a1), Ctypes_Tlong(si2, a2)) => Cop_cmp_case_pl;
      #|  (Ctypes_Tlong(si1, a1), Ctypes_Tpointer(t2, a2)) => Cop_cmp_case_lp;
      #|  (left, right) => Cop_cmp_default
      #|}
    ),
  )
  def(
    "cop_cmp_ptr",
    (
      #|∀ m : Mem, ∀ c : Comparison, ∀ v1 : Val, ∀ v2 : Val,
      #|cop_cmp_ptr(m, c, v1, v2) == option_map(val_of_bool, if archi_ptr64 {
      #|  val_cmplu_bool(mem_valid_pointer(m), c, v1, v2)
      #|} else {
      #|  val_cmpu_bool(mem_valid_pointer(m), c, v1, v2)
      #|})
    ),
  )
  def(
    "cop_sem_cmp",
    (
      #|∀ c : Comparison, ∀ v1 : Val, ∀ t1 : Ctypes_type, ∀ v2 : Val, ∀ t2 : Ctypes_type, ∀ m : Mem,
      #|cop_sem_cmp(c, v1, t1, v2, t2, m) == match cop_classify_cmp(t1, t2) {
      #|  Cop_cmp_case_pp => cop_cmp_ptr(m, c, v1, v2);
      #|  Cop_cmp_case_pi(si) => match v2 {
      #|    Vint(n2) => cop_cmp_ptr(m, c, v1, vptrofs(cop_ptrofs_of_int(si, n2)));
      #|    Vptr(b, ofs) => if archi_ptr64 { NONE } else { cop_cmp_ptr(m, c, v1, v2) };
      #|    other => NONE
      #|  };
      #|  Cop_cmp_case_ip(si) => match v1 {
      #|    Vint(n1) => cop_cmp_ptr(m, c, vptrofs(cop_ptrofs_of_int(si, n1)), v2);
      #|    Vptr(b, ofs) => if archi_ptr64 { NONE } else { cop_cmp_ptr(m, c, v1, v2) };
      #|    other => NONE
      #|  };
      #|  Cop_cmp_case_pl => match v2 {
      #|    Vlong(n2) => cop_cmp_ptr(m, c, v1, vptrofs(ptrofs_of_int64(n2)));
      #|    Vptr(b, ofs) => if archi_ptr64 { cop_cmp_ptr(m, c, v1, v2) } else { NONE };
      #|    other => NONE
      #|  };
      #|  Cop_cmp_case_lp => match v1 {
      #|    Vlong(n1) => cop_cmp_ptr(m, c, vptrofs(ptrofs_of_int64(n1)), v2);
      #|    Vptr(b, ofs) => if archi_ptr64 { cop_cmp_ptr(m, c, v1, v2) } else { NONE };
      #|    other => NONE
      #|  };
      #|  Cop_cmp_default => cop_sem_binarith(
      #|    sg => n1 => n2 => SOME(val_of_bool(match sg {
      #|      Ctypes_Signed => integers_cmp(c, n1, n2); Ctypes_Unsigned => integers_cmpu(c, n1, n2)
      #|    })),
      #|    sg => n1 => n2 => SOME(val_of_bool(match sg {
      #|      Ctypes_Signed => integers_cmp(c, n1, n2); Ctypes_Unsigned => integers_cmpu(c, n1, n2)
      #|    })),
      #|    n1 => n2 => SOME(val_of_bool(float_cmp(c, n1, n2))),
      #|    n1 => n2 => SOME(val_of_bool(float32_cmp(c, n1, n2))),
      #|    v1, t1, v2, t2, m)
      #|}
    ),
  )
}

///|
fn define_cop_fun_and_switch() -> Unit raise {
  datatype(
    "cop_classify_fun_cases",
    "enum Cop_classify_fun_cases { Cop_fun_case_f(List[Ctypes_type], Ctypes_type, Calling_convention); Cop_fun_default }",
  )
  def(
    "cop_classify_fun",
    (
      #|∀ ty : Ctypes_type, cop_classify_fun(ty) == match ty {
      #|  Ctypes_Tfunction(args, res, cc) => Cop_fun_case_f(args, res, cc);
      #|  Ctypes_Tpointer(Ctypes_Tfunction(args, res, cc), a) => Cop_fun_case_f(args, res, cc);
      #|  other => Cop_fun_default
      #|}
    ),
  )
  datatype(
    "cop_classify_switch_cases",
    "enum Cop_classify_switch_cases { Cop_switch_case_i; Cop_switch_case_l; Cop_switch_default }",
  )
  def(
    "cop_classify_switch",
    (
      #|∀ ty : Ctypes_type, cop_classify_switch(ty) == match ty {
      #|  Ctypes_Tint(sz, sg, a) => Cop_switch_case_i;
      #|  Ctypes_Tlong(sg, a) => Cop_switch_case_l;
      #|  other => Cop_switch_default
      #|}
    ),
  )
  def(
    "cop_sem_switch_arg",
    (
      #|∀ v : Val, ∀ ty : Ctypes_type, cop_sem_switch_arg(v, ty) == match cop_classify_switch(ty) {
      #|  Cop_switch_case_i => match v { Vint(n) => SOME(integers_unsigned(n)); other => NONE };
      #|  Cop_switch_case_l => match v { Vlong(n) => SOME(integers_unsigned(n)); other => NONE };
      #|  Cop_switch_default => NONE
      #|}
    ),
  )
}

///|
fn define_cop_operations() -> Unit raise {
  def(
    "cop_sem_unary_operation",
    (
      #|∀ op : Cop_unary_operation, ∀ v : Val, ∀ ty : Ctypes_type, ∀ m : Mem,
      #|cop_sem_unary_operation(op, v, ty, m) == match op {
      #|  Cop_Onotbool => cop_sem_notbool(v, ty, m);
      #|  Cop_Onotint => cop_sem_notint(v, ty);
      #|  Cop_Oneg => cop_sem_neg(v, ty);
      #|  Cop_Oabsfloat => cop_sem_absfloat(v, ty)
      #|}
    ),
  )
  def(
    "cop_sem_binary_operation",
    (
      #|∀ cenv : Ctypes_composite_env, ∀ op : Cop_binary_operation,
      #|∀ v1 : Val, ∀ t1 : Ctypes_type, ∀ v2 : Val, ∀ t2 : Ctypes_type, ∀ m : Mem,
      #|cop_sem_binary_operation(cenv, op, v1, t1, v2, t2, m) == match op {
      #|  Cop_Oadd => cop_sem_add(cenv, v1, t1, v2, t2, m);
      #|  Cop_Osub => cop_sem_sub(cenv, v1, t1, v2, t2, m);
      #|  Cop_Omul => cop_sem_mul(v1, t1, v2, t2, m);
      #|  Cop_Omod => cop_sem_mod(v1, t1, v2, t2, m);
      #|  Cop_Odiv => cop_sem_div(v1, t1, v2, t2, m);
      #|  Cop_Oand => cop_sem_and(v1, t1, v2, t2, m);
      #|  Cop_Oor => cop_sem_or(v1, t1, v2, t2, m);
      #|  Cop_Oxor => cop_sem_xor(v1, t1, v2, t2, m);
      #|  Cop_Oshl => cop_sem_shl(v1, t1, v2, t2);
      #|  Cop_Oshr => cop_sem_shr(v1, t1, v2, t2);
      #|  Cop_Oeq => cop_sem_cmp(Ceq, v1, t1, v2, t2, m);
      #|  Cop_One => cop_sem_cmp(Cne, v1, t1, v2, t2, m);
      #|  Cop_Olt => cop_sem_cmp(Clt, v1, t1, v2, t2, m);
      #|  Cop_Ogt => cop_sem_cmp(Cgt, v1, t1, v2, t2, m);
      #|  Cop_Ole => cop_sem_cmp(Cle, v1, t1, v2, t2, m);
      #|  Cop_Oge => cop_sem_cmp(Cge, v1, t1, v2, t2, m)
      #|}
    ),
  )
  def(
    "cop_sem_incrdecr",
    (
      #|∀ cenv : Ctypes_composite_env, ∀ id : Cop_incr_or_decr, ∀ v : Val, ∀ ty : Ctypes_type, ∀ m : Mem,
      #|cop_sem_incrdecr(cenv, id, v, ty, m) == match id {
      #|  Cop_Incr => cop_sem_add(cenv, v, ty, Vint(integers_one), ctypes_type_int32s, m);
      #|  Cop_Decr => cop_sem_sub(cenv, v, ty, Vint(integers_one), ctypes_type_int32s, m)
      #|}
    ),
  )
  def(
    "cop_incrdecr_type",
    (
      #|∀ ty : Ctypes_type, cop_incrdecr_type(ty) == match ctypes_typeconv(ty) {
      #|  Ctypes_Tpointer(t, a) => Ctypes_Tpointer(t, a);
      #|  Ctypes_Tint(sz, sg, a) => Ctypes_Tint(sz, sg, ctypes_noattr);
      #|  Ctypes_Tlong(sg, a) => Ctypes_Tlong(sg, ctypes_noattr);
      #|  Ctypes_Tfloat(sz, a) => Ctypes_Tfloat(sz, ctypes_noattr);
      #|  other => Ctypes_Tvoid
      #|}
    ),
  )
}

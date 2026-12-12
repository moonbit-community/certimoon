// CompCert's common/Values.v (v3.18), first part: the type of values, the
// operations on values (lines 20-1088), the lemmas on types,
// normalization, booleans and comparisons, the "less defined than"
// relation, and memory injections.
//
// Differences from Coq:
// - block is Positive; Val.x is val_x; Vzero, Vtrue, Vnullptr, ... are
//   lowercased (vzero, vtrue, vnullptr), since a capital starts a
//   constructor in the term syntax.
// - Val.eq, has_type_dec and eq_block are HOL's equality and `if`, and are
//   not ported; Coq's Props (has_type, has_argtype, ...) are Bool.
// - Coq's `match v1, v2` is a match on the pair (v1, v2); its `_` arms are
//   variable patterns, and its or-patterns are written out, one arm each.
// - The section variable valid_ptr of COMPARISONS is the first argument of
//   cmpu_bool, cmplu_bool, cmpu and cmplu; the `Let` weak_valid_ptr is
//   val_weak_valid_ptr(valid_ptr, b, ofs).
// - Int.min_signed is -(two_power_nat(32) / 2), and Int64.min_signed
//   -(two_power_nat(64) / 2), as lib's integers.mbt writes min_signed.
// - Coq's local assertions in negate_cmpu_bool and swap_cmpu_bool are the
//   lemmas val_cmp_different_blocks_negate and _swap; val_integers_one_zero
//   (not in Coq) collects the facts on Int.zero and Int.one they compute.
// - Remaining algebraic results outside the slice include rolml_zero
//   (needs Int64.rolm_zero), cast8unsigned_and, cast16unsigned_and,
//   add_commut through shrxl_shrl_2, negate_cmpf_eq through
//   cmpu_ne_1_optbool, and zero_ext_and through rolm_ge_zero.
// - lessdef (lines 2060-2300) and memory injections (lines 2300-2729) are
//   ported below, with their own notes.

///|
/// The match of `v` on `arms`, with `v1 => dflt` for Coq's `_`.
fn match1(v : String, arms : String, dflt : String) -> String {
  "(match \{v} { \{arms}; v0 => \{dflt} })"
}

///|
/// The match of the pair (v1, v2) on `arms`, with Coq's `_, _ => dflt`.
fn match2(arms : String, dflt : String) -> String {
  "(match (v1, v2) { \{arms}; (w1, w2) => \{dflt} })"
}

///|
fn define_values() -> Unit raise {
  let _ = datatype(
    "val",
    "enum Val { Vundef; Vint(Word[32]); Vlong(Word[64]); Vfloat(Word[64]); Vsingle(Word[32]); Vptr(Positive, Word[64]) }",
  )
  let i32 = (s : String) => "(\{s} : Word[32])"
  let i64 = (s : String) => "(\{s} : Word[64])"
  let _ = def("vzero", "vzero == Vint(\{i32("integers_zero")})")
  let _ = def("vone", "vone == Vint(\{i32("integers_one")})")
  let _ = def("vmone", "vmone == Vint(\{i32("integers_mone")})")
  let _ = def("vtrue", "vtrue == Vint(\{i32("integers_one")})")
  let _ = def("vfalse", "vfalse == Vint(\{i32("integers_zero")})")
  let _ = def(
    "vnullptr",
    "vnullptr == (if archi_ptr64 { Vlong(\{i64("integers_zero")}) } else { Vint(\{i32("integers_zero")}) })",
  )
  let _ = def(
    "vptrofs",
    "∀ n : Word[64], vptrofs(n) == (if archi_ptr64 { Vlong(ptrofs_to_int64(n)) } else { Vint(ptrofs_to_int(n)) })",
  )
  let _ = def(
    "val_has_type",
    "∀ v : Val, ∀ t : Typ, val_has_type(v, t) == (match (v, t) { (Vundef, t1) => T; (Vint(n), Tint) => T; (Vlong(n1), Tlong) => T; (Vfloat(f), Tfloat) => T; (Vsingle(f1), Tsingle) => T; (Vptr(b, ofs), Tint) => !archi_ptr64; (Vptr(b, ofs), Tlong) => archi_ptr64; (Vint(n), Tany32) => T; (Vsingle(f1), Tany32) => T; (Vptr(b, ofs), Tany32) => !archi_ptr64; (v1, Tany64) => T; (v1, t1) => F })",
  )
  let _ = def(
    "val_has_type_list",
    "(val_has_type_list : (List[Val], List[Typ]) -> Bool)(NIL, NIL) == T && val_has_type_list(NIL, CONS(t1, ts)) == F && val_has_type_list(CONS(v1, vs), NIL) == F && val_has_type_list(CONS(v1, vs), CONS(t1, ts)) == (val_has_type(v1, t1) && val_has_type_list(vs, ts))",
  )
  let _ = def(
    "val_has_opttype",
    "∀ v : Val, ∀ ot : Option[Typ], val_has_opttype(v, ot) == (match ot { NONE => v == Vundef; SOME(t) => val_has_type(v, t) })",
  )
  // has_argtype and has_rettype differ in their last arms only
  let xarms = "(Xbool, Vint(n)) => n == integers_zero || n == integers_one; (Xint8signed, Vint(n)) => n == integers_sign_ext(int_of_num(8), n); (Xint8unsigned, Vint(n)) => n == integers_zero_ext(int_of_num(8), n); (Xint16signed, Vint(n)) => n == integers_sign_ext(int_of_num(16), n); (Xint16unsigned, Vint(n)) => n == integers_zero_ext(int_of_num(16), n); (Xint, Vint(n)) => T; (Xint, Vptr(b, ofs)) => !archi_ptr64; (Xlong, Vlong(n1)) => T; (Xlong, Vptr(b, ofs)) => archi_ptr64; (Xfloat, Vfloat(f)) => T; (Xsingle, Vsingle(f1)) => T; (Xptr, Vptr(b, ofs)) => T; (Xptr, Vint(n)) => !archi_ptr64; (Xptr, Vlong(n1)) => archi_ptr64; (Xany32, Vint(n)) => T; (Xany32, Vsingle(f1)) => T; (Xany32, Vptr(b, ofs)) => !archi_ptr64"
  let _ = def(
    "val_has_argtype",
    "∀ v : Val, ∀ x : Xtype, val_has_argtype(v, x) == (match (x, v) { \{xarms}; (Xany64, Vint(n)) => T; (Xany64, Vlong(n1)) => T; (Xany64, Vptr(b, ofs)) => T; (Xany64, Vsingle(f1)) => T; (Xany64, Vfloat(f)) => T; (Xvoid, v1) => T; (x1, v1) => F })",
  )
  let _ = def(
    "val_has_argtype_list",
    "∀ vl : List[Val], ∀ xl : List[Xtype], val_has_argtype_list(vl, xl) == list_forall2((v : Val) => (x : Xtype) => val_has_argtype(v, x), vl, xl)",
  )
  let _ = def(
    "val_has_rettype",
    "∀ v : Val, ∀ r : Xtype, val_has_rettype(v, r) == (match (r, v) { \{xarms}; (Xany64, v1) => T; (x1, Vundef) => T; (x1, v1) => F })",
  )
  let _ = inductive("val_bool_of_val", [("val_bool_of_val", "(Val, Bool) -> Bool")], [
    "val_bool_of_val(Vint(n), !integers_eq(n, integers_zero))",
  ])
  // the operations of one argument: (name, arms, default)
  let unops = [
    ("neg", "Vint(n) => Vint(integers_neg(n))", "Vundef"),
    ("negf", "Vfloat(f) => Vfloat(float_neg(f))", "Vundef"),
    ("absf", "Vfloat(f) => Vfloat(float_abs(f))", "Vundef"),
    ("negfs", "Vsingle(f) => Vsingle(float32_neg(f))", "Vundef"),
    ("absfs", "Vsingle(f) => Vsingle(float32_abs(f))", "Vundef"),
    ("intoffloat", "Vfloat(f) => option_map(Vint, float_to_int(f))", "NONE"),
    ("intuoffloat", "Vfloat(f) => option_map(Vint, float_to_intu(f))", "NONE"),
    ("floatofint", "Vint(n) => SOME(Vfloat(float_of_int(n)))", "NONE"),
    ("floatofintu", "Vint(n) => SOME(Vfloat(float_of_intu(n)))", "NONE"),
    ("intofsingle", "Vsingle(f) => option_map(Vint, float32_to_int(f))", "NONE"),
    ("intuofsingle", "Vsingle(f) => option_map(Vint, float32_to_intu(f))", "NONE"),
    ("singleofint", "Vint(n) => SOME(Vsingle(float32_of_int(n)))", "NONE"),
    ("singleofintu", "Vint(n) => SOME(Vsingle(float32_of_intu(n)))", "NONE"),
    ("negint", "Vint(n) => Vint(integers_neg(n))", "Vundef"),
    ("notint", "Vint(n) => Vint(integers_not(n))", "Vundef"),
    ("singleoffloat", "Vfloat(f) => Vsingle(float_to_single(f))", "Vundef"),
    ("floatofsingle", "Vsingle(f) => Vfloat(float_of_single(f))", "Vundef"),
    ("negative", "Vint(n) => Vint(integers_negative(n))", "Vundef"),
    ("loword", "Vlong(n) => Vint(int64_loword(n))", "Vundef"),
    ("hiword", "Vlong(n) => Vint(int64_hiword(n))", "Vundef"),
    ("negl", "Vlong(n) => Vlong(integers_neg(n))", "Vundef"),
    ("notl", "Vlong(n) => Vlong(integers_not(n))", "Vundef"),
    ("longofint", "Vint(n) => Vlong(integers_repr(integers_signed(n)))", "Vundef"),
    ("longofintu", "Vint(n) => Vlong(integers_repr(integers_unsigned(n)))", "Vundef"),
    ("longoffloat", "Vfloat(f) => option_map(Vlong, float_to_long(f))", "NONE"),
    ("longuoffloat", "Vfloat(f) => option_map(Vlong, float_to_longu(f))", "NONE"),
    ("longofsingle", "Vsingle(f) => option_map(Vlong, float32_to_long(f))", "NONE"),
    ("longuofsingle", "Vsingle(f) => option_map(Vlong, float32_to_longu(f))", "NONE"),
    ("floatoflong", "Vlong(n) => SOME(Vfloat(float_of_long(n)))", "NONE"),
    ("floatoflongu", "Vlong(n) => SOME(Vfloat(float_of_longu(n)))", "NONE"),
    ("singleoflong", "Vlong(n) => SOME(Vsingle(float32_of_long(n)))", "NONE"),
    ("singleoflongu", "Vlong(n) => SOME(Vsingle(float32_of_longu(n)))", "NONE"),
    (
      "negativel",
      "Vlong(n) => Vint(integers_repr(integers_unsigned(integers_negative(n))))",
      "Vundef",
    ),
  ]
  for u in unops {
    let _ = def("val_\{u.0}", "∀ v : Val, val_\{u.0}(v) == \{match1("v", u.1, u.2)}")
  }
  let _ = def(
    "val_maketotal",
    "∀ ov : Option[Val], val_maketotal(ov) == (match ov { SOME(v) => v; NONE => Vundef })",
  )
  let _ = def("val_of_bool", "∀ b : Bool, val_of_bool(b) == (if b { vtrue } else { vfalse })")
  let _ = def("val_is_bool", "∀ v : Val, val_is_bool(v) == (v == vtrue || v == vfalse)")
  let _ = def("val_norm_bool", "∀ v : Val, val_norm_bool(v) == (if val_is_bool(v) { v } else { Vundef })")
  let _ = def(
    "val_boolval",
    "∀ v : Val, val_boolval(v) == \{match1("v", "Vint(n) => val_of_bool(!integers_eq(n, integers_zero)); Vptr(b, ofs) => vtrue", "Vundef")}",
  )
  let _ = def(
    "val_notbool",
    "∀ v : Val, val_notbool(v) == \{match1("v", "Vint(n) => val_of_bool(integers_eq(n, integers_zero)); Vptr(b, ofs) => vfalse", "Vundef")}",
  )
  for e in [
    ("zero_ext", "Vint(n) => Vint(integers_zero_ext(nbits, n))"),
    ("sign_ext", "Vint(n) => Vint(integers_sign_ext(nbits, n))"),
    ("zero_ext_l", "Vlong(n) => Vlong(integers_zero_ext(nbits, n))"),
    ("sign_ext_l", "Vlong(n) => Vlong(integers_sign_ext(nbits, n))"),
  ] {
    let _ = def(
      "val_\{e.0}",
      "∀ nbits : Int, ∀ v : Val, val_\{e.0}(nbits, v) == \{match1("v", e.1, "Vundef")}",
    )
  }
  let min32 = "integers_repr(-zdiv(two_power_nat(32), int_of_num(2)))"
  let min64 = "integers_repr(-zdiv(two_power_nat(64), int_of_num(2)))"
  // the shifts of a 32-bit value by a 32-bit amount, and of a 64-bit value
  // by a 32-bit amount (Int64's primed shifts)
  let shift = (c : String, op : String, bound : String) => "(\{c}(n1), Vint(n2)) => (if integers_ltu(n2, \{bound}) { \{c}(\{op}(n1, n2)) } else { Vundef })"
  let iws = "(integers_iwordsize : Word[32])"
  let iws64 = "int64_iwordsize'"
  // the operations of two arguments: (name, arms, default)
  let binops = [
    (
      "add",
      "(Vint(n1), Vint(n2)) => Vint(integers_add(n1, n2)); (Vptr(b1, ofs1), Vint(n2)) => (if archi_ptr64 { Vundef } else { Vptr(b1, integers_add(ofs1, ptrofs_of_int(n2))) }); (Vint(n1), Vptr(b2, ofs2)) => (if archi_ptr64 { Vundef } else { Vptr(b2, integers_add(ofs2, ptrofs_of_int(n1))) })",
      "Vundef",
    ),
    (
      "sub",
      "(Vint(n1), Vint(n2)) => Vint(integers_sub(n1, n2)); (Vptr(b1, ofs1), Vint(n2)) => (if archi_ptr64 { Vundef } else { Vptr(b1, integers_sub(ofs1, ptrofs_of_int(n2))) }); (Vptr(b1, ofs1), Vptr(b2, ofs2)) => (if archi_ptr64 { Vundef } else { if b1 == b2 { Vint(ptrofs_to_int(integers_sub(ofs1, ofs2))) } else { Vundef } })",
      "Vundef",
    ),
    ("mul", "(Vint(n1), Vint(n2)) => Vint(integers_mul(n1, n2))", "Vundef"),
    ("mulhs", "(Vint(n1), Vint(n2)) => Vint(integers_mulhs(n1, n2))", "Vundef"),
    ("mulhu", "(Vint(n1), Vint(n2)) => Vint(integers_mulhu(n1, n2))", "Vundef"),
    (
      "divs",
      "(Vint(n1), Vint(n2)) => (if integers_eq(n2, integers_zero) || integers_eq(n1, \{min32}) && integers_eq(n2, integers_mone) { NONE } else { SOME(Vint(integers_divs(n1, n2))) })",
      "NONE",
    ),
    (
      "mods",
      "(Vint(n1), Vint(n2)) => (if integers_eq(n2, integers_zero) || integers_eq(n1, \{min32}) && integers_eq(n2, integers_mone) { NONE } else { SOME(Vint(integers_mods(n1, n2))) })",
      "NONE",
    ),
    (
      "divu",
      "(Vint(n1), Vint(n2)) => (if integers_eq(n2, integers_zero) { NONE } else { SOME(Vint(integers_divu(n1, n2))) })",
      "NONE",
    ),
    (
      "modu",
      "(Vint(n1), Vint(n2)) => (if integers_eq(n2, integers_zero) { NONE } else { SOME(Vint(integers_modu(n1, n2))) })",
      "NONE",
    ),
    (
      "sub_overflow",
      "(Vint(n1), Vint(n2)) => Vint(integers_sub_overflow(n1, n2, integers_zero))",
      "Vundef",
    ),
    ("and", "(Vint(n1), Vint(n2)) => Vint(integers_and(n1, n2))", "Vundef"),
    ("or", "(Vint(n1), Vint(n2)) => Vint(integers_or(n1, n2))", "Vundef"),
    ("xor", "(Vint(n1), Vint(n2)) => Vint(integers_xor(n1, n2))", "Vundef"),
    ("shl", shift("Vint", "integers_shl", iws), "Vundef"),
    ("shr", shift("Vint", "integers_shr", iws), "Vundef"),
    ("shr_carry", shift("Vint", "integers_shr_carry", iws), "Vundef"),
    (
      "shrx",
      "(Vint(n1), Vint(n2)) => (if integers_ltu(n2, \{i32("integers_repr(int_of_num(31))")}) { SOME(Vint(integers_shrx(n1, n2))) } else { NONE })",
      "NONE",
    ),
    ("shru", shift("Vint", "integers_shru", iws), "Vundef"),
    ("rol", "(Vint(n1), Vint(n2)) => Vint(integers_rol(n1, n2))", "Vundef"),
    ("ror", "(Vint(n1), Vint(n2)) => Vint(integers_ror(n1, n2))", "Vundef"),
    ("addf", "(Vfloat(f1), Vfloat(f2)) => Vfloat(float_add(f1, f2))", "Vundef"),
    ("subf", "(Vfloat(f1), Vfloat(f2)) => Vfloat(float_sub(f1, f2))", "Vundef"),
    ("mulf", "(Vfloat(f1), Vfloat(f2)) => Vfloat(float_mul(f1, f2))", "Vundef"),
    ("divf", "(Vfloat(f1), Vfloat(f2)) => Vfloat(float_div(f1, f2))", "Vundef"),
    ("floatofwords", "(Vint(n1), Vint(n2)) => Vfloat(float_from_words(n1, n2))", "Vundef"),
    ("addfs", "(Vsingle(f1), Vsingle(f2)) => Vsingle(float32_add(f1, f2))", "Vundef"),
    ("subfs", "(Vsingle(f1), Vsingle(f2)) => Vsingle(float32_sub(f1, f2))", "Vundef"),
    ("mulfs", "(Vsingle(f1), Vsingle(f2)) => Vsingle(float32_mul(f1, f2))", "Vundef"),
    ("divfs", "(Vsingle(f1), Vsingle(f2)) => Vsingle(float32_div(f1, f2))", "Vundef"),
    ("longofwords", "(Vint(n1), Vint(n2)) => Vlong(int64_ofwords(n1, n2))", "Vundef"),
    (
      "addl",
      "(Vlong(n1), Vlong(n2)) => Vlong(integers_add(n1, n2)); (Vptr(b1, ofs1), Vlong(n2)) => (if archi_ptr64 { Vptr(b1, integers_add(ofs1, ptrofs_of_int64(n2))) } else { Vundef }); (Vlong(n1), Vptr(b2, ofs2)) => (if archi_ptr64 { Vptr(b2, integers_add(ofs2, ptrofs_of_int64(n1))) } else { Vundef })",
      "Vundef",
    ),
    (
      "subl",
      "(Vlong(n1), Vlong(n2)) => Vlong(integers_sub(n1, n2)); (Vptr(b1, ofs1), Vlong(n2)) => (if archi_ptr64 { Vptr(b1, integers_sub(ofs1, ptrofs_of_int64(n2))) } else { Vundef }); (Vptr(b1, ofs1), Vptr(b2, ofs2)) => (if !archi_ptr64 { Vundef } else { if b1 == b2 { Vlong(ptrofs_to_int64(integers_sub(ofs1, ofs2))) } else { Vundef } })",
      "Vundef",
    ),
    ("mull", "(Vlong(n1), Vlong(n2)) => Vlong(integers_mul(n1, n2))", "Vundef"),
    ("mull'", "(Vint(n1), Vint(n2)) => Vlong(int64_mul'(n1, n2))", "Vundef"),
    ("mullhs", "(Vlong(n1), Vlong(n2)) => Vlong(integers_mulhs(n1, n2))", "Vundef"),
    ("mullhu", "(Vlong(n1), Vlong(n2)) => Vlong(integers_mulhu(n1, n2))", "Vundef"),
    (
      "divls",
      "(Vlong(n1), Vlong(n2)) => (if integers_eq(n2, integers_zero) || integers_eq(n1, \{min64}) && integers_eq(n2, integers_mone) { NONE } else { SOME(Vlong(integers_divs(n1, n2))) })",
      "NONE",
    ),
    (
      "modls",
      "(Vlong(n1), Vlong(n2)) => (if integers_eq(n2, integers_zero) || integers_eq(n1, \{min64}) && integers_eq(n2, integers_mone) { NONE } else { SOME(Vlong(integers_mods(n1, n2))) })",
      "NONE",
    ),
    (
      "divlu",
      "(Vlong(n1), Vlong(n2)) => (if integers_eq(n2, integers_zero) { NONE } else { SOME(Vlong(integers_divu(n1, n2))) })",
      "NONE",
    ),
    (
      "modlu",
      "(Vlong(n1), Vlong(n2)) => (if integers_eq(n2, integers_zero) { NONE } else { SOME(Vlong(integers_modu(n1, n2))) })",
      "NONE",
    ),
    (
      "subl_overflow",
      "(Vlong(n1), Vlong(n2)) => Vint(integers_repr(integers_unsigned(integers_sub_overflow(n1, n2, integers_zero))))",
      "Vundef",
    ),
    ("andl", "(Vlong(n1), Vlong(n2)) => Vlong(integers_and(n1, n2))", "Vundef"),
    ("orl", "(Vlong(n1), Vlong(n2)) => Vlong(integers_or(n1, n2))", "Vundef"),
    ("xorl", "(Vlong(n1), Vlong(n2)) => Vlong(integers_xor(n1, n2))", "Vundef"),
    ("shll", shift("Vlong", "int64_shl'", iws64), "Vundef"),
    ("shrl", shift("Vlong", "int64_shr'", iws64), "Vundef"),
    ("shrlu", shift("Vlong", "int64_shru'", iws64), "Vundef"),
    (
      "shrxl",
      "(Vlong(n1), Vint(n2)) => (if integers_ltu(n2, \{i32("integers_repr(int_of_num(63))")}) { SOME(Vlong(int64_shrx'(n1, n2))) } else { NONE })",
      "NONE",
    ),
    ("shrl_carry", shift("Vlong", "int64_shr_carry'", iws64), "Vundef"),
    (
      "roll",
      "(Vlong(n1), Vint(n2)) => Vlong(integers_rol(n1, integers_repr(integers_unsigned(n2))))",
      "Vundef",
    ),
    (
      "rorl",
      "(Vlong(n1), Vint(n2)) => Vlong(integers_ror(n1, integers_repr(integers_unsigned(n2))))",
      "Vundef",
    ),
  ]
  for b in binops {
    let _ = def("val_\{b.0}", "∀ v1 : Val, ∀ v2 : Val, val_\{b.0}(v1, v2) == \{match2(b.1, b.2)}")
  }
  let _ = def(
    "val_add_carry",
    "∀ v1 : Val, ∀ v2 : Val, ∀ cin : Val, val_add_carry(v1, v2, cin) == (match (v1, v2, cin) { (Vint(n1), Vint(n2), Vint(c)) => Vint(integers_add_carry(n1, n2, c)); (w1, w2, w3) => Vundef })",
  )
  let _ = def(
    "val_addl_carry",
    "∀ v1 : Val, ∀ v2 : Val, ∀ cin : Val, val_addl_carry(v1, v2, cin) == (match (v1, v2, cin) { (Vlong(n1), Vlong(n2), Vlong(c)) => Vlong(integers_add_carry(n1, n2, c)); (w1, w2, w3) => Vundef })",
  )
  let _ = def(
    "val_rolm",
    "∀ v : Val, ∀ amount : Word[32], ∀ mask : Word[32], val_rolm(v, amount, mask) == \{match1("v", "Vint(n) => Vint(integers_rolm(n, amount, mask))", "Vundef")}",
  )
  let _ = def(
    "val_rolml",
    "∀ v : Val, ∀ amount : Word[32], ∀ mask : Word[64], val_rolml(v, amount, mask) == \{match1("v", "Vlong(n) => Vlong(integers_rolm(n, integers_repr(integers_unsigned(amount)), mask))", "Vundef")}",
  )
  // COMPARISONS
  let vp = "valid_ptr : (Positive, Int) -> Bool"
  let _ = def(
    "val_weak_valid_ptr",
    "∀ \{vp}, ∀ b : Positive, ∀ ofs : Int, val_weak_valid_ptr(valid_ptr, b, ofs) == (valid_ptr(b, ofs) || valid_ptr(b, ofs - int_of_num(1)))",
  )
  let c = "∀ c : Comparison, ∀ v1 : Val, ∀ v2 : Val, "
  let _ = def(
    "val_cmp_bool",
    c + "val_cmp_bool(c, v1, v2) == \{match2("(Vint(n1), Vint(n2)) => SOME(integers_cmp(c, n1, n2))", "NONE")}",
  )
  let _ = def(
    "val_cmp_different_blocks",
    "∀ c : Comparison, val_cmp_different_blocks(c) == (match c { Ceq => SOME(F); Cne => SOME(T); c1 => NONE })",
  )
  // cmpu_bool and cmplu_bool: `ptr` is the condition for pointers to be
  // compared at this width, `ty` the integer constructor
  let cmpu = (ctor : String, ptr : String) => {
    let weak = (b : String, o : String) => "val_weak_valid_ptr(valid_ptr, \{b}, integers_unsigned(\{o}))"
    let valid = (b : String, o : String) => "valid_ptr(\{b}, integers_unsigned(\{o}))"
    match2(
      "(\{ctor}(n1), \{ctor}(n2)) => SOME(integers_cmpu(c, n1, n2)); (\{ctor}(n1), Vptr(b2, ofs2)) => (if !(\{ptr}) { NONE } else { if integers_eq(n1, integers_zero) && \{weak("b2", "ofs2")} { val_cmp_different_blocks(c) } else { NONE } }); (Vptr(b1, ofs1), Vptr(b2, ofs2)) => (if !(\{ptr}) { NONE } else { if b1 == b2 { if \{weak("b1", "ofs1")} && \{weak("b2", "ofs2")} { SOME(integers_cmpu(c, ofs1, ofs2)) } else { NONE } } else { if \{valid("b1", "ofs1")} && \{valid("b2", "ofs2")} { val_cmp_different_blocks(c) } else { NONE } } }); (Vptr(b1, ofs1), \{ctor}(n2)) => (if !(\{ptr}) { NONE } else { if integers_eq(n2, integers_zero) && \{weak("b1", "ofs1")} { val_cmp_different_blocks(c) } else { NONE } })",
      "NONE",
    )
  }
  let _ = def("val_cmpu_bool", "∀ \{vp}, " + c + "val_cmpu_bool(valid_ptr, c, v1, v2) == \{cmpu("Vint", "!archi_ptr64")}")
  let _ = def(
    "val_cmpf_bool",
    c + "val_cmpf_bool(c, v1, v2) == \{match2("(Vfloat(f1), Vfloat(f2)) => SOME(float_cmp(c, f1, f2))", "NONE")}",
  )
  let _ = def(
    "val_cmpfs_bool",
    c + "val_cmpfs_bool(c, v1, v2) == \{match2("(Vsingle(f1), Vsingle(f2)) => SOME(float32_cmp(c, f1, f2))", "NONE")}",
  )
  let _ = def(
    "val_cmpl_bool",
    c + "val_cmpl_bool(c, v1, v2) == \{match2("(Vlong(n1), Vlong(n2)) => SOME(integers_cmp(c, n1, n2))", "NONE")}",
  )
  let _ = def("val_cmplu_bool", "∀ \{vp}, " + c + "val_cmplu_bool(valid_ptr, c, v1, v2) == \{cmpu("Vlong", "archi_ptr64")}")
  let _ = def(
    "val_of_optbool",
    "∀ ob : Option[Bool], val_of_optbool(ob) == (match ob { SOME(b) => (if b { vtrue } else { vfalse }); NONE => Vundef })",
  )
  let _ = def("val_cmp", c + "val_cmp(c, v1, v2) == val_of_optbool(val_cmp_bool(c, v1, v2))")
  let _ = def("val_cmpu", "∀ \{vp}, " + c + "val_cmpu(valid_ptr, c, v1, v2) == val_of_optbool(val_cmpu_bool(valid_ptr, c, v1, v2))")
  let _ = def("val_cmpf", c + "val_cmpf(c, v1, v2) == val_of_optbool(val_cmpf_bool(c, v1, v2))")
  let _ = def("val_cmpfs", c + "val_cmpfs(c, v1, v2) == val_of_optbool(val_cmpfs_bool(c, v1, v2))")
  let _ = def("val_cmpl", c + "val_cmpl(c, v1, v2) == option_map(val_of_bool, val_cmpl_bool(c, v1, v2))")
  let _ = def(
    "val_cmplu",
    "∀ \{vp}, " + c + "val_cmplu(valid_ptr, c, v1, v2) == option_map(val_of_bool, val_cmplu_bool(valid_ptr, c, v1, v2))",
  )
  let _ = def(
    "val_maskzero_bool",
    "∀ v : Val, ∀ mask : Word[32], val_maskzero_bool(v, mask) == \{match1("v", "Vint(n) => SOME(integers_eq(integers_and(n, mask), integers_zero))", "NONE")}",
  )
  let _ = def(
    "val_offset_ptr",
    "∀ v : Val, ∀ delta : Word[64], val_offset_ptr(v, delta) == \{match1("v", "Vptr(b, ofs) => Vptr(b, integers_add(ofs, delta))", "Vundef")}",
  )
  let _ = def(
    "val_normalize",
    "∀ v : Val, ∀ ty : Typ, val_normalize(v, ty) == (match (v, ty) { (Vundef, t1) => Vundef; (Vint(n), Tint) => v; (Vlong(n1), Tlong) => v; (Vfloat(f), Tfloat) => v; (Vsingle(f1), Tsingle) => v; (Vptr(b, ofs), Tint) => (if archi_ptr64 { Vundef } else { v }); (Vptr(b, ofs), Tany32) => (if archi_ptr64 { Vundef } else { v }); (Vptr(b, ofs), Tlong) => (if archi_ptr64 { v } else { Vundef }); (Vint(n), Tany32) => v; (Vsingle(f1), Tany32) => v; (v1, Tany64) => v; (v1, t1) => Vundef })",
  )
  let _ = def(
    "val_select",
    "∀ cmp : Option[Bool], ∀ v1 : Val, ∀ v2 : Val, ∀ ty : Typ, val_select(cmp, v1, v2, ty) == (match cmp { SOME(b) => val_normalize(if b { v1 } else { v2 }, ty); NONE => Vundef })",
  )
  let _ = def(
    "val_load_result",
    "∀ chunk : Memory_chunk, ∀ v : Val, val_load_result(chunk, v) == (match (chunk, v) { (Mbool, Vint(n)) => val_norm_bool(Vint(integers_zero_ext(int_of_num(8), n))); (Mint8signed, Vint(n)) => Vint(integers_sign_ext(int_of_num(8), n)); (Mint8unsigned, Vint(n)) => Vint(integers_zero_ext(int_of_num(8), n)); (Mint16signed, Vint(n)) => Vint(integers_sign_ext(int_of_num(16), n)); (Mint16unsigned, Vint(n)) => Vint(integers_zero_ext(int_of_num(16), n)); (Mint32, Vint(n)) => Vint(n); (Mint32, Vptr(b, ofs)) => (if archi_ptr64 { Vundef } else { Vptr(b, ofs) }); (Mint64, Vlong(n1)) => Vlong(n1); (Mint64, Vptr(b, ofs)) => (if archi_ptr64 { Vptr(b, ofs) } else { Vundef }); (Mfloat32, Vsingle(f1)) => Vsingle(f1); (Mfloat64, Vfloat(f)) => Vfloat(f); (Many32, Vint(n)) => v; (Many32, Vsingle(f1)) => v; (Many32, Vptr(b, ofs)) => (if archi_ptr64 { Vundef } else { v }); (Many64, v1) => v; (c1, v1) => Vundef })",
  )
}

///|
fn prove_values() -> Unit raise {
  let ptr64 = thm("archi_ptr64")
  let has_type = thm("val_has_type")
  let cases_on = (v : String, ty : String, name : String) => @tactics.struct_cases_tac(
    @bool.ispec(tm("(\{v} : \{ty})"), @ind_types.cases(name)),
  )
  let _ = lemma(
    "Vptr_has_type",
    "∀ b : Positive, ∀ ofs : Word[64], val_has_type(Vptr(b, ofs), tptr)",
    rw([has_type, thm("tptr"), ptr64]),
  )
  let _ = lemma(
    "Vnullptr_has_type",
    "val_has_type(vnullptr, tptr)",
    rw([has_type, thm("vnullptr"), thm("tptr"), ptr64]),
  )
  let has_subtype = lemma(
    "has_subtype",
    "∀ ty1 : Typ, ∀ ty2 : Typ, ∀ v : Val, subtype(ty1, ty2) → val_has_type(v, ty1) → val_has_type(v, ty2)",
    seq([
      @tactics.gen_tac,
      cases_on("ty1", "Typ", "typ"),
      @tactics.gen_tac,
      cases_on("ty2", "Typ", "typ"),
      @tactics.gen_tac,
      cases_on("v", "Val", "val"),
      rw([thm("subtype"), has_type, ptr64]),
    ]),
  )
  let _ = lemma(
    "has_subtype_list",
    "∀ tyl1 : List[Typ], ∀ tyl2 : List[Typ], ∀ vl : List[Val], subtype_list(tyl1, tyl2) → val_has_type_list(vl, tyl1) → val_has_type_list(vl, tyl2)",
    seq([
      @lists.list_induct_tac,
      @tactics.gen_tac,
      cases_on("tyl2", "List[Typ]", "list"),
      @tactics.gen_tac,
      cases_on("vl", "List[Val]", "list"),
      rw([thm("subtype_list"), thm("val_has_type_list")]),
      meson([has_subtype]),
    ]),
  )
  let _ = lemma(
    "has_proj_xtype",
    "∀ v : Val, ∀ t : Xtype, val_has_rettype(v, t) → val_has_type(v, proj_xtype(t))",
    seq([
      @tactics.gen_tac,
      cases_on("v", "Val", "val"),
      @tactics.gen_tac,
      cases_on("t", "Xtype", "xtype"),
      rw([thm("val_has_rettype"), has_type, thm("proj_xtype"), thm("tptr"), ptr64]),
    ]),
  )
  let _ = lemma(
    "has_inj_type",
    "∀ v : Val, ∀ t : Typ, val_has_type(v, t) → val_has_rettype(v, inj_type(t))",
    seq([
      @tactics.gen_tac,
      cases_on("v", "Val", "val"),
      @tactics.gen_tac,
      cases_on("t", "Typ", "typ"),
      rw([thm("val_has_rettype"), has_type, thm("inj_type"), ptr64]),
    ]),
  )
  let normalize = thm("val_normalize")
  let _ = lemma(
    "normalize_type",
    "∀ v : Val, ∀ ty : Typ, val_has_type(val_normalize(v, ty), ty)",
    seq([
      @tactics.gen_tac,
      cases_on("v", "Val", "val"),
      @tactics.gen_tac,
      cases_on("ty", "Typ", "typ"),
      rw([normalize, has_type, ptr64]),
    ]),
  )
  let _ = lemma(
    "normalize_idem",
    "∀ v : Val, ∀ ty : Typ, val_has_type(v, ty) → val_normalize(v, ty) == v",
    seq([
      @tactics.gen_tac,
      cases_on("v", "Val", "val"),
      @tactics.gen_tac,
      cases_on("ty", "Typ", "typ"),
      rw([normalize, has_type, ptr64]),
    ]),
  )
  let _ = lemma(
    "norm_bool_cases",
    "∀ v : Val, val_norm_bool(v) == Vundef || val_norm_bool(v) == vfalse || val_norm_bool(v) == vtrue",
    seq([
      @tactics.gen_tac,
      rw([thm("val_norm_bool"), thm("val_is_bool")]),
      @class.cond_cases_tac,
      meson([]),
    ]),
  )
  let load_result = thm("val_load_result")
  let small = int_arith_rule(
    "int_of_num(0) < int_of_num(8) && int_of_num(0) < int_of_num(16) && int_of_num(0) <= int_of_num(8) && int_of_num(0) <= int_of_num(16)",
  )
  let xtype = lemma(
    "load_result_xtype",
    "∀ chunk : Memory_chunk, ∀ v : Val, val_has_rettype(val_load_result(chunk, v), xtype_of_chunk(chunk))",
    seq([
      @tactics.gen_tac,
      cases_on("chunk", "Memory_chunk", "memory_chunk"),
      @tactics.gen_tac,
      cases_on("v", "Val", "val"),
      rw([load_result, thm("xtype_of_chunk"), ptr64]),
      // Mbool: norm_bool gives Vundef, Vfalse or Vtrue
      @tactics.try_tac(
        @tactics.strip_assume_tac(
          @bool.ispec(tm("Vint(integers_zero_ext(int_of_num(8), (a : Word[32])))"), thm("norm_bool_cases")),
        ),
      ),
      asm_simp([
        thm("val_has_rettype"),
        thm("vtrue"),
        thm("vfalse"),
        ptr64,
        thm("integers_sign_ext_idem"),
        thm("integers_zero_ext_idem"),
        small,
      ]),
    ]),
  )
  let _ = lemma(
    "load_result_type",
    "∀ chunk : Memory_chunk, ∀ v : Val, val_has_type(val_load_result(chunk, v), type_of_chunk(chunk))",
    meson([xtype, thm("has_proj_xtype"), thm("proj_xtype_of_chunk")]),
  )
  let _ = lemma(
    "load_result_same",
    "∀ v : Val, ∀ ty : Typ, val_has_type(v, ty) → val_load_result(chunk_of_type(ty), v) == v",
    seq([
      @tactics.gen_tac,
      cases_on("v", "Val", "val"),
      @tactics.gen_tac,
      cases_on("ty", "Typ", "typ"),
      rw([has_type, load_result, thm("chunk_of_type"), ptr64]),
    ]),
  )
  prove_values_cmp()

}

///|
/// Values.v lines 1139-2026: booleans, and the negation and swapping of
/// comparisons.
fn prove_values_cmp() -> Unit raise {
  let ptr64 = thm("archi_ptr64")
  let cases_on = (v : String, ty : String, name : String) => @tactics.struct_cases_tac(
    @bool.ispec(tm("(\{v} : \{ty})"), @ind_types.cases(name)),
  )
  let b_cases = (v : String) => seq([@tactics.gen_tac, cases_on(v, "Bool", "bool")])
  let ob_cases = seq([
    @tactics.gen_tac,
    cases_on("ob", "Option[Bool]", "option"),
    @tactics.try_tac(cases_on("a", "Bool", "bool")),
  ])
  let of_bool = thm("val_of_bool")
  let of_optbool = thm("val_of_optbool")
  let notbool = thm("val_notbool")
  let vtrue = thm("vtrue")
  let vfalse = thm("vfalse")
  let val_inj = @ind_types.injectivity("val")
  let val_distinct = @ind_types.distinctness("val")
  let bool_of_val_cases = thm("val_bool_of_val_cases")
  // the facts about 0 and 1 the boolean values need
  let one_zero = lemma(
    "val_integers_one_zero",
    "!integers_eq((integers_one : Word[32]), integers_zero) && integers_eq((integers_zero : Word[32]), integers_zero) && integers_eq((integers_one : Word[32]), integers_one) && !integers_eq((integers_zero : Word[32]), integers_one)",
    meson([thm("integers_eq_true"), thm("integers_eq_false"), thm("integers_one_not_zero")]),
  )
  let bools = [of_bool, of_optbool, notbool, vtrue, vfalse, val_inj, val_distinct, one_zero, thm("option_map")]
  let _ = lemma(
    "bool_of_val_of_bool",
    "∀ b1 : Bool, ∀ b2 : Bool, val_bool_of_val(val_of_bool(b1), b2) → b1 == b2",
    seq([b_cases("b1"), rw([bool_of_val_cases] + bools), strip(), subst_vars(), meson([one_zero])]),
  )
  let _ = lemma(
    "bool_of_val_of_optbool",
    "∀ ob : Option[Bool], ∀ b : Bool, val_bool_of_val(val_of_optbool(ob), b) → ob == SOME(b)",
    seq([
      ob_cases,
      rw([bool_of_val_cases, @ind_types.injectivity("option")] + bools),
      strip(),
      subst_vars(),
      meson([one_zero]),
    ]),
  )
  let is_bool = thm("val_is_bool")
  let _ = lemma(
    "of_bool_is_bool",
    "∀ b : Bool, val_is_bool(val_of_bool(b))",
    seq([b_cases("b"), rw([is_bool] + bools)]),
  )
  let norm_bool = thm("val_norm_bool")
  let _ = lemma(
    "norm_bool_idem",
    "∀ v : Val, val_norm_bool(val_norm_bool(v)) == val_norm_bool(v)",
    seq([
      @tactics.gen_tac,
      rw([norm_bool]),
      @class.asm_cases_tac(tm("val_is_bool(v)")),
      asm_rw([@bool.ispec(tm("Vundef"), is_bool), vtrue, vfalse, val_distinct]),
    ]),
  )
  let _ = lemma(
    "notbool_negb_1",
    "∀ b : Bool, val_of_bool(!b) == val_notbool(val_of_bool(b))",
    seq([b_cases("b"), rw(bools)]),
  )
  let _ = lemma(
    "notbool_negb_2",
    "∀ b : Bool, val_of_bool(b) == val_notbool(val_of_bool(!b))",
    seq([b_cases("b"), rw(bools)]),
  )
  let not_of_optbool = lemma(
    "notbool_negb_3",
    "∀ ob : Option[Bool], val_of_optbool(option_map((b : Bool) => !b, ob)) == val_notbool(val_of_optbool(ob))",
    seq([ob_cases, rw(bools)]),
  )
  let _ = lemma(
    "notbool_idem2",
    "∀ b : Bool, val_notbool(val_notbool(val_of_bool(b))) == val_of_bool(b)",
    seq([b_cases("b"), rw(bools)]),
  )
  let _ = lemma(
    "notbool_idem3",
    "∀ x : Val, val_notbool(val_notbool(val_notbool(x))) == val_notbool(x)",
    seq([
      @tactics.gen_tac,
      cases_on("x", "Val", "val"),
      rw(bools),
      @tactics.try_tac(@class.cond_cases_tac),
      rw(bools),
    ]),
  )
  let _ = lemma(
    "notbool_idem4",
    "∀ ob : Option[Bool], val_notbool(val_notbool(val_of_optbool(ob))) == val_of_optbool(ob)",
    seq([ob_cases, rw(bools)]),
  )
  // every case of two values and of the conditions in the definition
  let by_cases = (defs : Array[@kernel.Thm], extra : Array[@kernel.Thm]) => seq([
    strip(),
    cases_on("x", "Val", "val"),
    cases_on("y", "Val", "val"),
    rw(defs + [ptr64, thm("option_map")] + extra),
    @tactics.try_tac(rw([ptr64])),
    @tactics.repeat_tac(@class.cond_cases_tac),
    asm_rw([thm("option_map")] + extra),
    // the cases split on a condition already decided are contradictory
    @tactics.try_tac(meson([])),
  ])
  let cdb = thm("val_cmp_different_blocks")
  let cmp_kinds = (c : String) => seq([@tactics.gen_tac, cases_on(c, "Comparison", "comparison")])
  let cdb_negate = lemma(
    "val_cmp_different_blocks_negate",
    "∀ c : Comparison, val_cmp_different_blocks(negate_comparison(c)) == option_map((b : Bool) => !b, val_cmp_different_blocks(c))",
    seq([cmp_kinds("c"), rw([cdb, thm("negate_comparison"), thm("option_map")])]),
  )
  let cdb_swap = lemma(
    "val_cmp_different_blocks_swap",
    "∀ c : Comparison, val_cmp_different_blocks(swap_comparison(c)) == val_cmp_different_blocks(c)",
    seq([cmp_kinds("c"), rw([cdb, thm("swap_comparison")])]),
  )
  let cxy = "∀ c : Comparison, ∀ x : Val, ∀ y : Val, "
  let vcxy = "∀ valid_ptr : (Positive, Int) -> Bool, " + cxy
  let negb = "option_map((b : Bool) => !b, "
  let negate_cmp_bool = lemma(
    "negate_cmp_bool",
    cxy + "val_cmp_bool(negate_comparison(c), x, y) == " + negb + "val_cmp_bool(c, x, y))",
    by_cases([thm("val_cmp_bool")], [thm("integers_negate_cmp")]),
  )
  let negate_cmpu_bool = lemma(
    "negate_cmpu_bool",
    vcxy + "val_cmpu_bool(valid_ptr, negate_comparison(c), x, y) == " + negb + "val_cmpu_bool(valid_ptr, c, x, y))",
    by_cases([thm("val_cmpu_bool")], [thm("integers_negate_cmpu"), cdb_negate]),
  )
  let _ = lemma(
    "negate_cmpl_bool",
    cxy + "val_cmpl_bool(negate_comparison(c), x, y) == " + negb + "val_cmpl_bool(c, x, y))",
    by_cases([thm("val_cmpl_bool")], [thm("integers_negate_cmp")]),
  )
  let _ = lemma(
    "negate_cmplu_bool",
    vcxy + "val_cmplu_bool(valid_ptr, negate_comparison(c), x, y) == " + negb + "val_cmplu_bool(valid_ptr, c, x, y))",
    by_cases([thm("val_cmplu_bool")], [thm("integers_negate_cmpu"), cdb_negate]),
  )
  let _ = lemma(
    "not_of_optbool",
    "∀ ob : Option[Bool], val_of_optbool(option_map((b : Bool) => !b, ob)) == val_notbool(val_of_optbool(ob))",
    rw([not_of_optbool]),
  )
  let _ = lemma(
    "negate_cmp",
    cxy + "val_cmp(negate_comparison(c), x, y) == val_notbool(val_cmp(c, x, y))",
    rw([thm("val_cmp"), negate_cmp_bool, not_of_optbool]),
  )
  let _ = lemma(
    "negate_cmpu",
    vcxy + "val_cmpu(valid_ptr, negate_comparison(c), x, y) == val_notbool(val_cmpu(valid_ptr, c, x, y))",
    rw([thm("val_cmpu"), negate_cmpu_bool, not_of_optbool]),
  )
  let _ = lemma(
    "swap_cmp_bool",
    cxy + "val_cmp_bool(swap_comparison(c), x, y) == val_cmp_bool(c, y, x)",
    by_cases([thm("val_cmp_bool")], [thm("integers_swap_cmp")]),
  )
  let _ = lemma(
    "swap_cmpu_bool",
    vcxy + "val_cmpu_bool(valid_ptr, swap_comparison(c), x, y) == val_cmpu_bool(valid_ptr, c, y, x)",
    by_cases([thm("val_cmpu_bool")], [thm("integers_swap_cmpu"), cdb_swap]),
  )
  let _ = lemma(
    "swap_cmpl_bool",
    cxy + "val_cmpl_bool(swap_comparison(c), x, y) == val_cmpl_bool(c, y, x)",
    by_cases([thm("val_cmpl_bool")], [thm("integers_swap_cmp")]),
  )
  let _ = lemma(
    "swap_cmplu_bool",
    vcxy + "val_cmplu_bool(valid_ptr, swap_comparison(c), x, y) == val_cmplu_bool(valid_ptr, c, y, x)",
    by_cases([thm("val_cmplu_bool")], [thm("integers_swap_cmpu"), cdb_swap]),
  )
}

///|
/// Values.v lines 2060-2300: the "less defined than" relation and the
/// operations that preserve it.
///
/// Not in Coq: val_lessdef_iff characterizes lessdef (its two rules), and
/// val_lessdef_list_nil and val_lessdef_list_cons are the cases of
/// lessdef_list; the proofs below go through them rather than through
/// inversion.
fn define_values_lessdef() -> Unit raise {
  let _ = inductive("val_lessdef", [("val_lessdef", "(Val, Val) -> Bool")], [
    "val_lessdef(v, v)", "val_lessdef(Vundef, v)",
  ])
  let _ = inductive("val_lessdef_list", [("val_lessdef_list", "(List[Val], List[Val]) -> Bool")], [
    "val_lessdef_list(NIL, NIL)",
    "val_lessdef(v1, v2) && val_lessdef_list(vl1, vl2) → val_lessdef_list(CONS(v1, vl1), CONS(v2, vl2))",
  ])
}

///|
fn prove_values_lessdef() -> Unit raise {
  let ptr64 = thm("archi_ptr64")
  let cases_on = (v : String, ty : String, name : String) => @tactics.struct_cases_tac(
    @bool.ispec(tm("(\{v} : \{ty})"), @ind_types.cases(name)),
  )
  let list_distinct = @ind_types.distinctness("list")
  let list_inj = @ind_types.injectivity("list")
  let val_distinct = @ind_types.distinctness("val")
  let ld = lemma(
    "val_lessdef_iff",
    "∀ v1 : Val, ∀ v2 : Val, val_lessdef(v1, v2) == (v1 == v2 || v1 == Vundef)",
    seq([rw([thm("val_lessdef_cases")]), meson([])]),
  )
  let ldl_cases = thm("val_lessdef_list_cases")
  let ldl_nil = lemma(
    "val_lessdef_list_nil",
    "∀ vl : List[Val], (val_lessdef_list(NIL, vl) == (vl == NIL)) && (val_lessdef_list(vl, NIL) == (vl == NIL))",
    seq([@tactics.gen_tac, @simp.once_rewrite_tac(ths([ldl_cases])), rw([list_distinct]), meson([])]),
  )
  let ldl_cons = lemma(
    "val_lessdef_list_cons",
    "∀ v1 : Val, ∀ vl1 : List[Val], ∀ v2 : Val, ∀ vl2 : List[Val], val_lessdef_list(CONS(v1, vl1), CONS(v2, vl2)) == (val_lessdef(v1, v2) && val_lessdef_list(vl1, vl2))",
    seq([
      strip(),
      @tactics.thenl(
        @tactics.eq_tac,
        @list.List([
          seq([
            @tactics.disch_then(th => @tactics.mp_tac(@simp.once_rewrite_rule(ths([ldl_cases]))(th))),
            rw([list_distinct, list_inj]),
            strip(),
            subst_vars(),
            asm_rw([]),
          ]),
          seq([strip(), @tactics.match_mp_tac(@bool.conjunct2(thm("val_lessdef_list_rules"))), asm_rw([])]),
        ]),
      ),
    ]),
  )
  // lessdef v1 v2 is v1 == v2 or v1 == Vundef: every case, rewritten with
  // `defs`; `split` is a variable to split on after the substitution
  let by_ld = (defs : Array[@kernel.Thm], split : Array[(String, String, String)]) => seq([
    rw([ld]),
    strip(),
    subst_vars(),
    seq(split.map(s => @tactics.try_tac(cases_on(s.0, s.1, s.2)))),
    rw(defs + [ld, ptr64, val_distinct]),
    @tactics.try_tac(meson([])),
  ])
  let _ = lemma(
    "lessdef_same",
    "∀ v1 : Val, ∀ v2 : Val, v1 == v2 → val_lessdef(v1, v2)",
    seq([rw([ld]), meson([])]),
  )
  let _ = lemma(
    "lessdef_trans",
    "∀ v1 : Val, ∀ v2 : Val, ∀ v3 : Val, val_lessdef(v1, v2) → val_lessdef(v2, v3) → val_lessdef(v1, v3)",
    seq([rw([ld]), meson([])]),
  )
  let mem = @lists.thm("MEM")
  let _ = lemma(
    "lessdef_list_inv",
    "∀ vl1 : List[Val], ∀ vl2 : List[Val], val_lessdef_list(vl1, vl2) → vl1 == vl2 || MEM(Vundef, vl1)",
    seq([
      @lists.list_induct_tac,
      @tactics.gen_tac,
      cases_on("vl2", "List[Val]", "list"),
      rw([ldl_nil, ldl_cons, ld, list_distinct, list_inj, mem]),
      meson([]),
    ]),
  )
  let _ = lemma(
    "lessdef_list_trans",
    "∀ vl1 : List[Val], ∀ vl2 : List[Val], val_lessdef_list(vl1, vl2) → (∀ vl3 : List[Val], val_lessdef_list(vl2, vl3) → val_lessdef_list(vl1, vl3))",
    seq([
      @lists.list_induct_tac,
      @tactics.gen_tac,
      cases_on("vl2", "List[Val]", "list"),
      @tactics.disch_then(th => seq([@tactics.gen_tac, cases_on("vl3", "List[Val]", "list"), @tactics.mp_tac(th)])),
      rw([ldl_nil, ldl_cons, ld, list_distinct]),
      meson([]),
    ]),
  )
  let chunk = [("chunk", "Memory_chunk", "memory_chunk")]
  let _ = lemma(
    "load_result_lessdef",
    "∀ chunk : Memory_chunk, ∀ v1 : Val, ∀ v2 : Val, val_lessdef(v1, v2) → val_lessdef(val_load_result(chunk, v1), val_load_result(chunk, v2))",
    by_ld([thm("val_load_result")], chunk),
  )
  let norm_bool = thm("val_norm_bool")
  let _ = lemma(
    "norm_bool_is_lessdef",
    "∀ v : Val, val_lessdef(val_norm_bool(v), v)",
    seq([@tactics.gen_tac, rw([norm_bool]), @class.cond_cases_tac, rw([ld])]),
  )
  let undef_is_bool = lemma(
    "val_is_bool_Vundef",
    "val_is_bool(Vundef) == F",
    rw([thm("val_is_bool"), thm("vtrue"), thm("vfalse"), val_distinct]),
  )
  let _ = lemma(
    "norm_bool_lessdef",
    "∀ v1 : Val, ∀ v2 : Val, val_lessdef(v1, v2) → val_lessdef(val_norm_bool(v1), val_norm_bool(v2))",
    by_ld([norm_bool, undef_is_bool], []),
  )
  let n = "∀ n : Int, ∀ v1 : Val, ∀ v2 : Val, val_lessdef(v1, v2) → "
  let _ = lemma(
    "zero_ext_lessdef",
    n + "val_lessdef(val_zero_ext(n, v1), val_zero_ext(n, v2))",
    by_ld([thm("val_zero_ext")], []),
  )
  let _ = lemma(
    "sign_ext_lessdef",
    n + "val_lessdef(val_sign_ext(n, v1), val_sign_ext(n, v2))",
    by_ld([thm("val_sign_ext")], []),
  )
  let _ = lemma(
    "singleoffloat_lessdef",
    "∀ v1 : Val, ∀ v2 : Val, val_lessdef(v1, v2) → val_lessdef(val_singleoffloat(v1), val_singleoffloat(v2))",
    by_ld([thm("val_singleoffloat")], []),
  )
  let two = "∀ v1 : Val, ∀ v1' : Val, ∀ v2 : Val, ∀ v2' : Val, val_lessdef(v1, v1') → val_lessdef(v2, v2') → "
  let split2 = [("v1'", "Val", "val"), ("v2'", "Val", "val")]
  let _ = lemma(
    "add_lessdef",
    two + "val_lessdef(val_add(v1, v2), val_add(v1', v2'))",
    by_ld([thm("val_add")], split2),
  )
  let _ = lemma(
    "addl_lessdef",
    two + "val_lessdef(val_addl(v1, v2), val_addl(v1', v2'))",
    by_ld([thm("val_addl")], split2),
  )
  // cmpu_bool and cmplu_bool: a comparison that is defined is the same with
  // more valid pointers
  let weak = thm("val_weak_valid_ptr")
  let opt_inj = @ind_types.injectivity("option")
  let opt_distinct = @ind_types.distinctness("option")
  let cmp_ld = (def_ : @kernel.Thm) => seq([
    rw([ld]),
    strip(),
    @tactics.pop_assum(th => @tactics.mp_tac(th)),
    subst_vars(),
    cases_on("v1'", "Val", "val"),
    cases_on("v2'", "Val", "val"),
    rw([def_, ptr64, opt_distinct]),
    @tactics.repeat_tac(@class.cond_cases_tac),
    asm_rw([opt_distinct, opt_inj]),
    @tactics.try_tac(meson([weak, opt_distinct])),
  ])
  let vv = "∀ valid_ptr : (Positive, Int) -> Bool, ∀ valid_ptr' : (Positive, Int) -> Bool, ∀ c : Comparison, " +
    "∀ v1 : Val, ∀ v1' : Val, ∀ v2 : Val, ∀ v2' : Val, ∀ b : Bool, (∀ b : Positive, ∀ ofs : Int, valid_ptr(b, ofs) → valid_ptr'(b, ofs)) → val_lessdef(v1, v1') → val_lessdef(v2, v2') → "
  let _ = lemma(
    "cmpu_bool_lessdef",
    vv + "val_cmpu_bool(valid_ptr, c, v1, v2) == SOME(b) → val_cmpu_bool(valid_ptr', c, v1', v2') == SOME(b)",
    cmp_ld(thm("val_cmpu_bool")),
  )
  let _ = lemma(
    "cmplu_bool_lessdef",
    vv + "val_cmplu_bool(valid_ptr, c, v1, v2) == SOME(b) → val_cmplu_bool(valid_ptr', c, v1', v2') == SOME(b)",
    cmp_ld(thm("val_cmplu_bool")),
  )
  let of_optbool = thm("val_of_optbool")
  let _ = lemma(
    "of_optbool_lessdef",
    "∀ ob : Option[Bool], ∀ ob' : Option[Bool], (∀ b : Bool, ob == SOME(b) → ob' == SOME(b)) → val_lessdef(val_of_optbool(ob), val_of_optbool(ob'))",
    seq([
      @tactics.gen_tac,
      cases_on("ob", "Option[Bool]", "option"),
      rw([of_optbool, ld, opt_inj, @theorems.thm("FORALL_UNWIND_THM1"), @theorems.thm("FORALL_UNWIND_THM2")]),
      strip(),
      asm_rw([of_optbool]),
    ]),
  )
  let _ = lemma(
    "longofwords_lessdef",
    "∀ v1 : Val, ∀ v2 : Val, ∀ v1' : Val, ∀ v2' : Val, val_lessdef(v1, v1') → val_lessdef(v2, v2') → val_lessdef(val_longofwords(v1, v2), val_longofwords(v1', v2'))",
    by_ld([thm("val_longofwords")], split2),
  )
  let one = "∀ v : Val, ∀ v' : Val, val_lessdef(v, v') → "
  let _ = lemma(
    "loword_lessdef",
    one + "val_lessdef(val_loword(v), val_loword(v'))",
    by_ld([thm("val_loword")], []),
  )
  let _ = lemma(
    "hiword_lessdef",
    one + "val_lessdef(val_hiword(v), val_hiword(v'))",
    by_ld([thm("val_hiword")], []),
  )
  let offset_ptr = thm("val_offset_ptr")
  let _ = lemma(
    "offset_ptr_zero",
    "∀ v : Val, val_lessdef(val_offset_ptr(v, integers_zero), v)",
    seq([@tactics.gen_tac, cases_on("v", "Val", "val"), rw([offset_ptr, thm("integers_add_zero"), ld])]),
  )
  let _ = lemma(
    "offset_ptr_assoc",
    "∀ v : Val, ∀ d1 : Word[64], ∀ d2 : Word[64], val_offset_ptr(val_offset_ptr(v, d1), d2) == val_offset_ptr(v, integers_add(d1, d2))",
    seq([@tactics.gen_tac, cases_on("v", "Val", "val"), rw([offset_ptr, thm("integers_add_assoc")])]),
  )
  let normalize = thm("val_normalize")
  let ty = [("ty", "Typ", "typ")]
  let _ = lemma(
    "lessdef_normalize",
    "∀ v : Val, ∀ ty : Typ, val_lessdef(val_normalize(v, ty), v)",
    seq([
      @tactics.gen_tac,
      cases_on("v", "Val", "val"),
      @tactics.gen_tac,
      cases_on("ty", "Typ", "typ"),
      rw([normalize, ptr64, ld]),
    ]),
  )
  let normalize_lessdef = lemma(
    "normalize_lessdef",
    "∀ v : Val, ∀ v' : Val, ∀ ty : Typ, val_lessdef(v, v') → val_lessdef(val_normalize(v, ty), val_normalize(v', ty))",
    by_ld([normalize], ty),
  )
  let _ = lemma(
    "select_lessdef",
    "∀ ob : Option[Bool], ∀ ob' : Option[Bool], ∀ v1 : Val, ∀ v1' : Val, ∀ v2 : Val, ∀ v2' : Val, ∀ ty : Typ, (ob == NONE || ob == ob') → val_lessdef(v1, v1') → val_lessdef(v2, v2') → val_lessdef(val_select(ob, v1, v2, ty), val_select(ob', v1', v2', ty))",
    seq([
      strip(),
      subst_vars(),
      rw([thm("val_select")]),
      @tactics.try_tac(cases_on("ob", "Option[Bool]", "option")),
      @tactics.try_tac(cases_on("ob'", "Option[Bool]", "option")),
      rw([]),
      @tactics.try_tac(cases_on("a", "Bool", "bool")),
      rw([]),
      @tactics.try_tac(
        seq([@tactics.match_mp_tac(normalize_lessdef), @tactics.first_assum(th => @tactics.accept_tac(th))]),
      ),
      @tactics.try_tac(rw([ld])),
    ]),
  )
  let argtype = thm("val_has_argtype")
  let argtype_ld = lemma(
    "has_argtype_lessdef",
    "∀ v : Val, ∀ r : Xtype, ∀ v' : Val, val_has_argtype(v, r) → val_lessdef(v, v') → val_has_argtype(v', r)",
    seq([
      rw([ld]),
      strip(),
      subst_vars(),
      @tactics.try_tac(@tactics.first_assum(th => @tactics.accept_tac(th))),
      @tactics.pop_assum(th => @tactics.mp_tac(th)),
      cases_on("r", "Xtype", "xtype"),
      cases_on("v'", "Val", "val"),
      rw([argtype, ptr64]),
    ]),
  )
  let f2_rules = thm("list_forall2_rules")
  let _ = lemma(
    "has_argtype_list_lessdef",
    "∀ vl : List[Val], ∀ rl : List[Xtype], ∀ vl' : List[Val], val_has_argtype_list(vl, rl) → val_lessdef_list(vl, vl') → val_has_argtype_list(vl', rl)",
    seq([
      rw([thm("val_has_argtype_list")]),
      @lists.list_induct_tac,
      @tactics.gen_tac,
      cases_on("rl", "List[Xtype]", "list"),
      @tactics.gen_tac,
      cases_on("vl'", "List[Val]", "list"),
      @simp.once_rewrite_tac(ths([thm("list_forall2_cases")])),
      rw([ldl_nil, ldl_cons, list_distinct, list_inj]),
      meson([argtype_ld]),
    ]),
  )
}


///|
/// For a goal `∃ b2, ∃ delta, f(b) == SOME((b2, delta)) && ...`: the
/// witnesses x and d of an assumption `f(b) == SOME((x, d))`, or of the
/// left-hand side itself if it is SOME((x, d)).
fn injection_witness() -> @tactics.Tactic {
  g => {
    let (_, body1) = @basics.dest_exists(g.1)
    let (_, body) = @basics.dest_exists(body1)
    let first = if @basics.is_conj(body) { @basics.dest_conj(body).0 } else { body }
    let (lhs, _) = @kernel.dest_eq(first)
    let witness = (r : @kernel.Term) => {
      let (x, d) = @pair.dest_pair(@kernel.rand(r))
      seq([@tactics.exists_tac(x), @tactics.exists_tac(d)])(g)
    }
    for a in g.0 {
      let (l, r) = @kernel.dest_eq(@kernel.concl(a.1)) catch { _ => continue }
      if @basics.aconv(l, lhs) {
        return witness(r) catch { _ => continue }
      }
    }
    // the goal's own `SOME((x, d)) == SOME((b2, delta))`
    witness(lhs) catch {
      _ => raise Failure("injection_witness: no witness")
    }
  }
}

///|
/// Two assumptions `f(b) == SOME(p)` and `f(b) == SOME(q)` (the same block,
/// injected twice): p == q, taken apart and substituted.
fn same_injection() -> @tactics.Tactic raise {
  let inj = ths([@ind_types.injectivity("option"), @pair.thm("PAIR_EQ")])
  let one = @tactics.first_x_assum(th1 => @tactics.first_assum(th2 => {
    let (l1, r1) = @kernel.dest_eq(@kernel.concl(th1))
    let (l2, r2) = @kernel.dest_eq(@kernel.concl(th2))
    if @basics.aconv(l1, l2) && !@basics.aconv(r1, r2) {
      @tactics.strip_assume_tac(@simp.rewrite_rule(inj)(@kernel.trans(@equal.sym(th1), th2)))
    } else {
      @tactics.no_tac
    }
  }))
  seq([subst_vars(), @tactics.repeat_tac(one), subst_vars()])
}

///|
/// Values.v lines 2300-2729: memory injections and the operations that
/// preserve them.
///
/// Differences from Coq:
/// - meminj is written out: (Positive) -> Option[(Positive, Int)].
/// - The section variable f of VAL_INJ_OPS is each lemma's first
///   quantified variable.
/// - Not in Coq: val_inject_iff characterizes inject by cases, and
///   val_inject_undef_l, val_inject_int_l, ... say what a value of each
///   kind injects to; the proofs go through them rather than inversion.
/// - values_inject.mbt proves cmpu_bool_inject and cmplu_bool_inject.
///   val_inject_pointers collects the hypotheses on pointer validity.
fn define_values_inject() -> Unit raise {
  let _ = inductive("val_inject", [("val_inject", "((Positive) -> Option[(Positive, Int)], Val, Val) -> Bool")], [
    "val_inject(mi, Vint(i), Vint(i))", "val_inject(mi, Vlong(i1), Vlong(i1))", "val_inject(mi, Vfloat(f), Vfloat(f))",
    "val_inject(mi, Vsingle(f1), Vsingle(f1))", "mi(b1) == SOME((b2, delta)) && ofs2 == integers_add(ofs1, integers_repr(delta)) → val_inject(mi, Vptr(b1, ofs1), Vptr(b2, ofs2))",
    "val_inject(mi, Vundef, v)",
  ])
  let _ = inductive(
    "val_inject_list",
    [("val_inject_list", "((Positive) -> Option[(Positive, Int)], List[Val], List[Val]) -> Bool")],
    [
      "val_inject_list(mi, NIL, NIL)",
      "val_inject(mi, v, v') && val_inject_list(mi, vl, vl') → val_inject_list(mi, CONS(v, vl), CONS(v', vl'))",
    ],
  )
  let m = "(Positive) -> Option[(Positive, Int)]"
  let _ = def(
    "inject_incr",
    "∀ f1 : \{m}, ∀ f2 : \{m}, inject_incr(f1, f2) == (∀ b : Positive, ∀ b' : Positive, ∀ delta : Int, f1(b) == SOME((b', delta)) → f2(b) == SOME((b', delta)))",
  )
  let _ = def("inject_id", "∀ b : Positive, inject_id(b) == SOME((b, int_of_num(0)))")
  let _ = def(
    "compose_meminj",
    "∀ f : \{m}, ∀ f' : \{m}, ∀ b : Positive, compose_meminj(f, f', b) == (match f(b) { NONE => NONE; SOME(p) => (match f'(FST(p)) { NONE => NONE; SOME(q) => SOME((FST(q), SND(p) + SND(q))) }) })",
  )
}

///|
fn prove_values_inject() -> Unit raise {
  let m = "(Positive) -> Option[(Positive, Int)]"
  let ptr64 = thm("archi_ptr64")
  let cases_on = (v : String, ty : String, name : String) => @tactics.struct_cases_tac(
    @bool.ispec(tm("(\{v} : \{ty})"), @ind_types.cases(name)),
  )
  let val_distinct = @ind_types.distinctness("val")
  let val_inj = @ind_types.injectivity("val")
  let opt_distinct = @ind_types.distinctness("option")
  let iff = lemma(
    "val_inject_iff",
    "∀ mi : \{m}, ∀ v1 : Val, ∀ v2 : Val, val_inject(mi, v1, v2) == (match (v1, v2) { (Vundef, w) => T; (Vint(i), Vint(j)) => j == i; (Vlong(i1), Vlong(j1)) => j1 == i1; (Vfloat(x), Vfloat(y)) => y == x; (Vsingle(x1), Vsingle(y1)) => y1 == x1; (Vptr(b1, ofs1), Vptr(b2, ofs2)) => (∃ delta : Int, mi(b1) == SOME((b2, delta)) && ofs2 == integers_add(ofs1, integers_repr(delta))); (w1, w2) => F })",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      cases_on("v1", "Val", "val"),
      @tactics.gen_tac,
      cases_on("v2", "Val", "val"),
      rw([thm("val_inject_cases"), val_distinct, val_inj]),
      meson([]),
    ]),
  )
  let mv = "∀ mi : \{m}, ∀ v : Val, "
  let by_v = seq([strip(), cases_on("v", "Val", "val"), rw([iff, val_distinct, val_inj]), @tactics.try_tac(meson([]))])
  let inj_l = [
    lemma("val_inject_undef_l", mv + "val_inject(mi, Vundef, v)", by_v),
    lemma(
      "val_inject_int_l",
      mv + "∀ i : Word[32], val_inject(mi, Vint(i), v) == (v == Vint(i))",
      by_v,
    ),
    lemma(
      "val_inject_long_l",
      mv + "∀ i : Word[64], val_inject(mi, Vlong(i), v) == (v == Vlong(i))",
      by_v,
    ),
    lemma(
      "val_inject_float_l",
      mv + "∀ x : Word[64], val_inject(mi, Vfloat(x), v) == (v == Vfloat(x))",
      by_v,
    ),
    lemma(
      "val_inject_single_l",
      mv + "∀ x : Word[32], val_inject(mi, Vsingle(x), v) == (v == Vsingle(x))",
      by_v,
    ),
    lemma(
      "val_inject_ptr_l",
      mv +
      "∀ b : Positive, ∀ ofs : Word[64], val_inject(mi, Vptr(b, ofs), v) == (∃ b2 : Positive, ∃ delta : Int, mi(b) == SOME((b2, delta)) && v == Vptr(b2, integers_add(ofs, integers_repr(delta))))",
      by_v,
    ),
  ]
  let words = [thm("integers_add_word"), thm("integers_sub_word"), thm("integers_sub_shifted")]
  // the left values split, the hypotheses on the right ones substituted,
  // `defs` rewritten, every condition split, and pointers re-injected
  let by_inj = (defs : Array[@kernel.Thm], vars : Array[(String, String, String)]) => seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    seq(vars.map(v => cases_on(v.0, v.1, v.2))),
    rw(inj_l),
    strip(),
    subst_vars(),
    rw(defs + [ptr64, val_distinct, val_inj] + inj_l),
    @tactics.repeat_tac(@class.cond_cases_tac),
    same_injection(),
    asm_rw(inj_l + [val_inj, val_distinct, thm("integers_sub_shifted")]),
    @tactics.try_tac(
      seq([injection_witness(), asm_rw([val_inj]), rw(words), by_rule(@words.word_rule)]),
    ),
    @tactics.try_tac(meson([])),
  ])
  let f = "∀ f : \{m}, "
  let vv = "∀ v1 : Val, ∀ v2 : Val, val_inject(f, v1, v2) → "
  let _ = lemma(
    "inject_ptrofs",
    "∀ mi : \{m}, ∀ i : Word[64], val_inject(mi, vptrofs(i), vptrofs(i))",
    rw([thm("vptrofs"), ptr64] + inj_l),
  )
  let _ = lemma(
    "load_result_inject",
    f + "∀ chunk : Memory_chunk, " + vv + "val_inject(f, val_load_result(chunk, v1), val_load_result(chunk, v2))",
    by_inj([thm("val_load_result"), thm("val_norm_bool")], [
      ("chunk", "Memory_chunk", "memory_chunk"),
      ("v1", "Val", "val"),
    ]),
  )
  let two = "∀ v1 : Val, ∀ v1' : Val, ∀ v2 : Val, ∀ v2' : Val, val_inject(f, v1, v1') → val_inject(f, v2, v2') → "
  let lr = [("v1", "Val", "val"), ("v2", "Val", "val")]
  let binop = (name : String) => lemma(
    name + "_inject",
    f + two + "val_inject(f, val_\{name}(v1, v2), val_\{name}(v1', v2'))",
    by_inj([thm("val_" + name)], lr),
  )
  let _ = binop("add")
  let _ = binop("sub")
  let _ = binop("addl")
  let _ = binop("subl")
  let _ = lemma(
    "offset_ptr_inject",
    f + "∀ v : Val, ∀ v' : Val, ∀ ofs : Word[64], val_inject(f, v, v') → val_inject(f, val_offset_ptr(v, ofs), val_offset_ptr(v', ofs))",
    by_inj([thm("val_offset_ptr")], [("v", "Val", "val")]),
  )
  let _ = lemma(
    "cmp_bool_inject",
    f + "∀ c : Comparison, ∀ v1 : Val, ∀ v2 : Val, ∀ v1' : Val, ∀ v2' : Val, ∀ b : Bool, val_inject(f, v1, v1') → val_inject(f, v2, v2') → val_cmp_bool(c, v1, v2) == SOME(b) → val_cmp_bool(c, v1', v2') == SOME(b)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      cases_on("v1", "Val", "val"),
      cases_on("v2", "Val", "val"),
      rw(inj_l),
      strip(),
      subst_vars(),
      // the comparison, the last hypothesis, back in the goal
      @tactics.pop_assum(th => @tactics.mp_tac(th)),
      rw([thm("val_cmp_bool"), opt_distinct]),
    ]),
  )
  let _ = lemma(
    "longofwords_inject",
    f + two + "val_inject(f, val_longofwords(v1, v2), val_longofwords(v1', v2'))",
    by_inj([thm("val_longofwords")], lr),
  )
  let one = "∀ v : Val, ∀ v' : Val, val_inject(f, v, v') → "
  let _ = lemma(
    "loword_inject",
    f + one + "val_inject(f, val_loword(v), val_loword(v'))",
    by_inj([thm("val_loword")], [("v", "Val", "val")]),
  )
  let _ = lemma(
    "hiword_inject",
    f + one + "val_inject(f, val_hiword(v), val_hiword(v'))",
    by_inj([thm("val_hiword")], [("v", "Val", "val")]),
  )
  let normalize_inject = lemma(
    "normalize_inject",
    f + "∀ v : Val, ∀ v' : Val, ∀ ty : Typ, val_inject(f, v, v') → val_inject(f, val_normalize(v, ty), val_normalize(v', ty))",
    by_inj([thm("val_normalize")], [("v", "Val", "val"), ("ty", "Typ", "typ")]),
  )
  let _ = lemma(
    "select_inject",
    f + "∀ ob : Option[Bool], ∀ ob' : Option[Bool], ∀ v1 : Val, ∀ v1' : Val, ∀ v2 : Val, ∀ v2' : Val, ∀ ty : Typ, (ob == NONE || ob == ob') → val_inject(f, v1, v1') → val_inject(f, v2, v2') → val_inject(f, val_select(ob, v1, v2, ty), val_select(ob', v1', v2', ty))",
    seq([
      strip(),
      subst_vars(),
      rw([thm("val_select")]),
      @tactics.try_tac(cases_on("ob", "Option[Bool]", "option")),
      @tactics.try_tac(cases_on("ob'", "Option[Bool]", "option")),
      rw(inj_l),
      @tactics.try_tac(cases_on("a", "Bool", "bool")),
      rw([]),
      @tactics.try_tac(
        seq([@tactics.match_mp_tac(normalize_inject), @tactics.first_assum(th => @tactics.accept_tac(th))]),
      ),
    ]),
  )
  let argtype = thm("val_has_argtype")
  let argtype_inj = lemma(
    "has_argtype_inject",
    f + "∀ v : Val, ∀ r : Xtype, ∀ v' : Val, val_has_argtype(v, r) → val_inject(f, v, v') → val_has_argtype(v', r)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      cases_on("v", "Val", "val"),
      rw(inj_l),
      strip(),
      subst_vars(),
      @tactics.repeat_tac(@tactics.pop_assum(th => @tactics.mp_tac(th))),
      cases_on("r", "Xtype", "xtype"),
      cases_on("v'", "Val", "val"),
      rw([argtype, ptr64]),
    ]),
  )
  let list_distinct = @ind_types.distinctness("list")
  let list_inj = @ind_types.injectivity("list")
  let il_cases = thm("val_inject_list_cases")
  let il_nil = lemma(
    "val_inject_list_nil",
    "∀ mi : \{m}, ∀ vl : List[Val], (val_inject_list(mi, NIL, vl) == (vl == NIL)) && (val_inject_list(mi, vl, NIL) == (vl == NIL))",
    seq([strip(), @simp.once_rewrite_tac(ths([il_cases])), rw([list_distinct]), meson([])]),
  )
  let il_cons = lemma(
    "val_inject_list_cons",
    "∀ mi : \{m}, ∀ v : Val, ∀ vl : List[Val], ∀ v' : Val, ∀ vl' : List[Val], val_inject_list(mi, CONS(v, vl), CONS(v', vl')) == (val_inject(mi, v, v') && val_inject_list(mi, vl, vl'))",
    seq([
      strip(),
      @tactics.thenl(
        @tactics.eq_tac,
        @list.List([
          seq([
            @tactics.disch_then(th => @tactics.mp_tac(@simp.once_rewrite_rule(ths([il_cases]))(th))),
            rw([list_distinct, list_inj]),
            strip(),
            subst_vars(),
            asm_rw([]),
          ]),
          seq([strip(), @tactics.match_mp_tac(@bool.conjunct2(thm("val_inject_list_rules"))), asm_rw([])]),
        ]),
      ),
    ]),
  )
  let list_split = (v : String) => seq([
    @lists.list_induct_tac,
    @tactics.repeat_tac(@tactics.gen_tac),
    cases_on(v, "List[Val]", "list"),
  ])
  let _ = lemma(
    "has_argtype_list_inject",
    f + "∀ vl : List[Val], ∀ rl : List[Xtype], ∀ vl' : List[Val], val_has_argtype_list(vl, rl) → val_inject_list(f, vl, vl') → val_has_argtype_list(vl', rl)",
    seq([
      @tactics.gen_tac,
      rw([thm("val_has_argtype_list")]),
      @lists.list_induct_tac,
      @tactics.gen_tac,
      cases_on("rl", "List[Xtype]", "list"),
      @tactics.gen_tac,
      cases_on("vl'", "List[Val]", "list"),
      @simp.once_rewrite_tac(ths([thm("list_forall2_cases")])),
      rw([il_nil, il_cons, list_distinct, list_inj]),
      meson([argtype_inj]),
    ]),
  )
  let incr = thm("inject_incr")
  let _ = lemma("inject_incr_refl", "∀ f : \{m}, inject_incr(f, f)", rw([incr]))
  let _ = lemma(
    "inject_incr_trans",
    "∀ f1 : \{m}, ∀ f2 : \{m}, ∀ f3 : \{m}, inject_incr(f1, f2) → inject_incr(f2, f3) → inject_incr(f1, f3)",
    seq([rw([incr]), meson([])]),
  )
  let incr_val = lemma(
    "val_inject_incr",
    "∀ f1 : \{m}, ∀ f2 : \{m}, ∀ v : Val, ∀ v' : Val, inject_incr(f1, f2) → val_inject(f1, v, v') → val_inject(f2, v, v')",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      cases_on("v", "Val", "val"),
      rw([incr] + inj_l),
      meson([]),
    ]),
  )
  let _ = lemma(
    "val_inject_list_incr",
    "∀ f1 : \{m}, ∀ f2 : \{m}, ∀ vl : List[Val], ∀ vl' : List[Val], inject_incr(f1, f2) → val_inject_list(f1, vl, vl') → val_inject_list(f2, vl, vl')",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      list_split("vl'"),
      rw([il_nil, il_cons, list_distinct]),
      meson([incr_val]),
    ]),
  )
  let id = "(b : Positive) => SOME((b, int_of_num(0)))"
  let zero_add = lemma(
    "val_integers_add_repr_zero",
    "∀ x : Word[64], integers_add(x, integers_repr(int_of_num(0))) == x",
    seq([rw([thm("integers_add_word"), thm("integers_repr")]), by_rule(@words.word_rule)]),
  )
  let ld = thm("val_lessdef_iff")
  let inject_lessdef = lemma(
    "val_inject_lessdef",
    "∀ v1 : Val, ∀ v2 : Val, val_lessdef(v1, v2) == val_inject(\{id}, v1, v2)",
    seq([
      @tactics.gen_tac,
      cases_on("v1", "Val", "val"),
      @tactics.gen_tac,
      cases_on("v2", "Val", "val"),
      rw([ld, val_distinct, val_inj, zero_add, @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")] + inj_l),
      @tactics.try_tac(seq([@tactics.eq_tac, strip(), subst_vars(), meson([zero_add])])),
    ]),
  )
  let ldl_nil = thm("val_lessdef_list_nil")
  let ldl_cons = thm("val_lessdef_list_cons")
  let _ = lemma(
    "val_inject_list_lessdef",
    "∀ vl1 : List[Val], ∀ vl2 : List[Val], val_lessdef_list(vl1, vl2) == val_inject_list(\{id}, vl1, vl2)",
    seq([list_split("vl2"), rw([ldl_nil, ldl_cons, il_nil, il_cons, list_distinct, inject_lessdef]), asm_rw([])]),
  )
  let _ = lemma(
    "val_inject_id",
    "∀ v1 : Val, ∀ v2 : Val, val_inject(inject_id, v1, v2) == val_lessdef(v1, v2)",
    seq([
      @tactics.gen_tac,
      cases_on("v1", "Val", "val"),
      @tactics.gen_tac,
      cases_on("v2", "Val", "val"),
      rw([ld, val_distinct, val_inj, zero_add, thm("inject_id"), @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")] + inj_l),
      @tactics.try_tac(seq([@tactics.eq_tac, strip(), subst_vars(), meson([zero_add])])),
    ]),
  )
  let add_repr = lemma(
    "val_integers_add_repr_add",
    "∀ x : Word[64], ∀ a : Int, ∀ b : Int, integers_add(integers_add(x, integers_repr(a)), integers_repr(b)) == integers_add(x, integers_repr(a + b))",
    seq([
      rw([thm("integers_add_word"), thm("integers_repr"), @words.thm("IWORD_INT_ADD")]),
      by_rule(@words.word_rule),
    ]),
  )
  let _ = lemma(
    "val_inject_compose",
    "∀ f : \{m}, ∀ f' : \{m}, ∀ v1 : Val, ∀ v2 : Val, ∀ v3 : Val, val_inject(f, v1, v2) → val_inject(f', v2, v3) → val_inject((b : Positive) => compose_meminj(f, f', b), v1, v3)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      cases_on("v1", "Val", "val"),
      rw(inj_l),
      // the first injection gives v2, which the second one then takes
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      subst_vars(),
      rw(inj_l),
      strip(),
      subst_vars(),
      rw(inj_l),
      @tactics.try_tac(
        seq([
          asm_rw([thm("compose_meminj"), @pair.thm("FST"), @pair.thm("SND")]),
          injection_witness(),
          rw([@ind_types.injectivity("option"), @pair.thm("PAIR_EQ"), val_inj, add_repr]),
        ]),
      ),
    ]),
  )
}

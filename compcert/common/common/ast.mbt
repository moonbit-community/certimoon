// CompCert's common/AST.v (v3.18), first part (lines 31-320): types,
// signatures, memory chunks and initialization data.
//
// Differences from Coq:
// - ident is Positive. The decision procedures (typ_eq, list_typ_eq,
//   xtype_eq, calling_convention_eq, signature_eq, chunk_eq) are HOL's
//   equality and are not ported.
// - Definitions named with a capital in Coq are lowercased, since a
//   capital starts a constructor in the term syntax: Tptr is tptr, Mptr is
//   mptr, Xsize_t is xsize_t. Lemmas keep their Coq names (typesize_Tptr).
// - The records calling_convention and signature are datatypes with one
//   constructor (Mkcallconv, Mksignature) and accessors; Coq's notation
//   `[ ---> y ]` for signatures is written out.
// - int, int64, ptrofs, float and float32 are Word[32], Word[64],
//   Word[64], Word[64] and Word[32] (lib/integers.mbt and PLAN.md,
//   decision 4).
// - subtype's or-patterns are written as separate arms.

///|
fn define_ast() -> Unit raise {
  let _ = datatype("typ", "enum Typ { Tint; Tfloat; Tlong; Tsingle; Tany32; Tany64 }")
  let _ = def("tptr", "tptr == (if archi_ptr64 { Tlong } else { Tint })")
  let _ = def(
    "typesize",
    "(typesize : (Typ) -> Int)(Tint) == int_of_num(4) && typesize(Tfloat) == int_of_num(8) && typesize(Tlong) == int_of_num(8) && typesize(Tsingle) == int_of_num(4) && typesize(Tany32) == int_of_num(4) && typesize(Tany64) == int_of_num(8)",
  )
  let _ = def(
    "subtype",
    "∀ ty1 : Typ, ∀ ty2 : Typ, subtype(ty1, ty2) == (match (ty1, ty2) { (Tint, Tint) => T; (Tlong, Tlong) => T; (Tfloat, Tfloat) => T; (Tsingle, Tsingle) => T; (Tint, Tany32) => T; (Tsingle, Tany32) => T; (Tany32, Tany32) => T; (t1, Tany64) => T; (t1, t2) => F })",
  )
  let _ = def(
    "subtype_list",
    "(subtype_list : (List[Typ], List[Typ]) -> Bool)(NIL, NIL) == T && subtype_list(NIL, CONS(ty2, tys2)) == F && subtype_list(CONS(ty1, tys1), NIL) == F && subtype_list(CONS(ty1, tys1), CONS(ty2, tys2)) == (subtype(ty1, ty2) && subtype_list(tys1, tys2))",
  )
  let _ = datatype(
    "xtype",
    "enum Xtype { Xbool; Xint8signed; Xint8unsigned; Xint16signed; Xint16unsigned; Xint; Xfloat; Xlong; Xsingle; Xptr; Xany32; Xany64; Xvoid }",
  )
  let _ = def("xsize_t", "xsize_t == (if archi_ptr64 { Xlong } else { Xint })")
  let _ = def(
    "inj_type",
    "(inj_type : (Typ) -> Xtype)(Tint) == Xint && inj_type(Tfloat) == Xfloat && inj_type(Tlong) == Xlong && inj_type(Tsingle) == Xsingle && inj_type(Tany32) == Xany32 && inj_type(Tany64) == Xany64",
  )
  let _ = def(
    "proj_xtype",
    "(proj_xtype : (Xtype) -> Typ)(Xbool) == Tint && proj_xtype(Xint8signed) == Tint && proj_xtype(Xint8unsigned) == Tint && proj_xtype(Xint16signed) == Tint && proj_xtype(Xint16unsigned) == Tint && proj_xtype(Xint) == Tint && proj_xtype(Xfloat) == Tfloat && proj_xtype(Xlong) == Tlong && proj_xtype(Xsingle) == Tsingle && proj_xtype(Xptr) == tptr && proj_xtype(Xany32) == Tany32 && proj_xtype(Xany64) == Tany64 && proj_xtype(Xvoid) == Tint",
  )
  let _ = datatype("calling_convention", "enum Calling_convention { Mkcallconv(Option[Int], Bool, Bool) }")
  let field = (name : String, rec : String, ctor : String, args : String, ty : String, v : String) => def(
    name,
    "(\{name} : (\{rec}) -> \{ty})(\{ctor}(\{args})) == \{v}",
  )
  let cc = ("Calling_convention", "Mkcallconv", "vararg, unproto, structret")
  let _ = field("cc_vararg", cc.0, cc.1, cc.2, "Option[Int]", "vararg")
  let _ = field("cc_unproto", cc.0, cc.1, cc.2, "Bool", "unproto")
  let _ = field("cc_structret", cc.0, cc.1, cc.2, "Bool", "structret")
  let _ = def("cc_default", "cc_default == Mkcallconv(NONE, F, F)")
  let _ = datatype("signature", "enum Signature { Mksignature(List[Xtype], Xtype, Calling_convention) }")
  let sg = ("Signature", "Mksignature", "args, res, cc")
  let _ = field("sig_args", sg.0, sg.1, sg.2, "List[Xtype]", "args")
  let _ = field("sig_res", sg.0, sg.1, sg.2, "Xtype", "res")
  let _ = field("sig_cc", sg.0, sg.1, sg.2, "Calling_convention", "cc")
  let _ = def("proj_sig_args", "∀ s : Signature, proj_sig_args(s) == MAP(proj_xtype, sig_args(s))")
  let _ = def("proj_sig_res", "∀ s : Signature, proj_sig_res(s) == proj_xtype(sig_res(s))")
  let _ = def("signature_main", "signature_main == Mksignature(NIL, Xint, cc_default)")
  let _ = datatype(
    "memory_chunk",
    "enum Memory_chunk { Mbool; Mint8signed; Mint8unsigned; Mint16signed; Mint16unsigned; Mint32; Mint64; Mfloat32; Mfloat64; Many32; Many64 }",
  )
  let _ = def("mptr", "mptr == (if archi_ptr64 { Mint64 } else { Mint32 })")
  let _ = def(
    "type_of_chunk",
    "(type_of_chunk : (Memory_chunk) -> Typ)(Mbool) == Tint && type_of_chunk(Mint8signed) == Tint && type_of_chunk(Mint8unsigned) == Tint && type_of_chunk(Mint16signed) == Tint && type_of_chunk(Mint16unsigned) == Tint && type_of_chunk(Mint32) == Tint && type_of_chunk(Mint64) == Tlong && type_of_chunk(Mfloat32) == Tsingle && type_of_chunk(Mfloat64) == Tfloat && type_of_chunk(Many32) == Tany32 && type_of_chunk(Many64) == Tany64",
  )
  let _ = def(
    "xtype_of_chunk",
    "(xtype_of_chunk : (Memory_chunk) -> Xtype)(Mbool) == Xbool && xtype_of_chunk(Mint8signed) == Xint8signed && xtype_of_chunk(Mint8unsigned) == Xint8unsigned && xtype_of_chunk(Mint16signed) == Xint16signed && xtype_of_chunk(Mint16unsigned) == Xint16unsigned && xtype_of_chunk(Mint32) == Xint && xtype_of_chunk(Mint64) == Xlong && xtype_of_chunk(Mfloat32) == Xsingle && xtype_of_chunk(Mfloat64) == Xfloat && xtype_of_chunk(Many32) == Xany32 && xtype_of_chunk(Many64) == Xany64",
  )
  let _ = def(
    "chunk_of_type",
    "(chunk_of_type : (Typ) -> Memory_chunk)(Tint) == Mint32 && chunk_of_type(Tfloat) == Mfloat64 && chunk_of_type(Tlong) == Mint64 && chunk_of_type(Tsingle) == Mfloat32 && chunk_of_type(Tany32) == Many32 && chunk_of_type(Tany64) == Many64",
  )
  let _ = datatype(
    "init_data",
    "enum Init_data { Init_int8(Word[32]); Init_int16(Word[32]); Init_int32(Word[32]); Init_int64(Word[64]); Init_float32(Word[32]); Init_float64(Word[64]); Init_space(Int); Init_addrof(Positive, Word[64]) }",
  )
  let _ = def(
    "init_data_size",
    "(init_data_size : (Init_data) -> Int)(Init_int8(a)) == int_of_num(1) && init_data_size(Init_int16(a)) == int_of_num(2) && init_data_size(Init_int32(a)) == int_of_num(4) && init_data_size(Init_int64(b)) == int_of_num(8) && init_data_size(Init_float32(a)) == int_of_num(4) && init_data_size(Init_float64(b)) == int_of_num(8) && init_data_size(Init_addrof(i, b)) == (if archi_ptr64 { int_of_num(8) } else { int_of_num(4) }) && init_data_size(Init_space(n)) == max(n, int_of_num(0))",
  )
  let _ = def(
    "init_data_list_size",
    "(init_data_list_size : (List[Init_data]) -> Int)(NIL) == int_of_num(0) && init_data_list_size(CONS(i, il)) == init_data_size(i) + init_data_list_size(il)",
  )
}

///|
fn prove_ast() -> Unit raise {
  let cases_on = (v : String, ty : String, name : String) => seq([
    @tactics.gen_tac,
    @tactics.struct_cases_tac(@bool.ispec(tm("(\{v} : \{ty})"), @ind_types.cases(name))),
  ])
  let ptr64 = thm("archi_ptr64")
  let _ = lemma(
    "typesize_pos",
    "∀ ty : Typ, typesize(ty) > int_of_num(0)",
    seq([cases_on("ty", "Typ", "typ"), rw([thm("typesize")]), int_arith()]),
  )
  let _ = lemma(
    "typesize_Tptr",
    "typesize(tptr) == (if archi_ptr64 { int_of_num(8) } else { int_of_num(4) })",
    rw([thm("tptr"), ptr64, thm("typesize")]),
  )
  let _ = lemma(
    "proj_inj_type",
    "∀ t : Typ, proj_xtype(inj_type(t)) == t",
    seq([cases_on("t", "Typ", "typ"), rw([thm("inj_type"), thm("proj_xtype")])]),
  )
  let _ = lemma(
    "type_of_Mptr",
    "type_of_chunk(mptr) == tptr",
    rw([thm("mptr"), thm("tptr"), ptr64, thm("type_of_chunk")]),
  )
  let _ = lemma(
    "proj_xtype_of_chunk",
    "∀ chunk : Memory_chunk, proj_xtype(xtype_of_chunk(chunk)) == type_of_chunk(chunk)",
    seq([
      cases_on("chunk", "Memory_chunk", "memory_chunk"),
      rw([thm("xtype_of_chunk"), thm("proj_xtype"), thm("type_of_chunk")]),
    ]),
  )
  let _ = lemma(
    "chunk_of_Tptr",
    "chunk_of_type(tptr) == mptr",
    rw([thm("tptr"), thm("mptr"), ptr64, thm("chunk_of_type")]),
  )
  let size_pos = lemma(
    "init_data_size_pos",
    "∀ i : Init_data, init_data_size(i) >= int_of_num(0)",
    seq([cases_on("i", "Init_data", "init_data"), rw([thm("init_data_size"), ptr64]), int_arith()]),
  )
  let _ = lemma(
    "init_data_list_size_pos",
    "∀ il : List[Init_data], init_data_list_size(il) >= int_of_num(0)",
    seq([
      @lists.list_induct_tac,
      rw([thm("init_data_list_size")]),
      int_arith() |> @tactics.try_tac,
      meson([size_pos, int_arith_rule("∀ a : Int, ∀ b : Int, a >= int_of_num(0) && b >= int_of_num(0) → a + b >= int_of_num(0)")]),
    ]),
  )
}

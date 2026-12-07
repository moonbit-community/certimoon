// CompCert's common/AST.v (v3.18), lines 31-456: types, signatures,
// memory chunks, initialization data, programs and their transformations.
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
/// The accessor `name` of the one-constructor datatype `rec`.
fn field(name : String, rec : String, ctor : String, args : String, ty : String, v : String) -> @kernel.Thm raise {
  def(name, "(\{name} : (\{rec}) -> \{ty})(\{ctor}(\{args})) == \{v}")
}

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

///|
/// AST.v lines 320-456: global variables and definitions, programs, their
/// definition maps, and the generic transformations of programs.
///
/// Differences from Coq:
/// - Coq's `do` notation is lib's bind; transf_globdefs is primitive
///   recursion over the list (as lib's mmap), with the matches on the head
///   inside.
/// - The transformations take Coq's section variables as their first
///   arguments: transform_program(transf, p), transf_globvar(transf_var, i,
///   g), transf_globdefs(transf_fun, transf_var, l), and so on.
fn define_ast_programs() -> Unit raise {
  let _ = datatype("globvar", "enum Globvar { Mkglobvar(V, List[Init_data], Bool, Bool) }")
  let gv = ("Globvar[V]", "Mkglobvar", "info, init, ro, vol")
  let _ = field("gvar_info", gv.0, gv.1, gv.2, "V", "info")
  let _ = field("gvar_init", gv.0, gv.1, gv.2, "List[Init_data]", "init")
  let _ = field("gvar_readonly", gv.0, gv.1, gv.2, "Bool", "ro")
  let _ = field("gvar_volatile", gv.0, gv.1, gv.2, "Bool", "vol")
  let _ = datatype("globdef", "enum Globdef { Gfun(F); Gvar(Globvar[V]) }")
  let _ = datatype(
    "program",
    "enum Program { Mkprogram(List[(Positive, Globdef[F, V])], List[Positive], Positive) }",
  )
  let pr = ("Program[F, V]", "Mkprogram", "defs, public, main")
  let _ = field("prog_defs", pr.0, pr.1, pr.2, "List[(Positive, Globdef[F, V])]", "defs")
  let _ = field("prog_public", pr.0, pr.1, pr.2, "List[Positive]", "public")
  let _ = field("prog_main", pr.0, pr.1, pr.2, "Positive", "main")
  let _ = def("prog_defs_names", "∀ p : Program[F, V], prog_defs_names(p) == MAP(FST, prog_defs(p))")
  let _ = def("prog_defmap", "∀ p : Program[F, V], prog_defmap(p) == ptree_of_list(prog_defs(p))")
  let _ = def(
    "transform_program_globdef",
    "∀ transf : (A) -> B, ∀ idg : (Positive, Globdef[A, V]), transform_program_globdef(transf, idg) == (match idg { (id, Gfun(f)) => (id, Gfun(transf(f))); (id, Gvar(v)) => (id, Gvar(v)) })",
  )
  let _ = def(
    "transform_program",
    "∀ transf : (A) -> B, ∀ p : Program[A, V], transform_program(transf, p) == Mkprogram(MAP((idg : (Positive, Globdef[A, V])) => transform_program_globdef(transf, idg), prog_defs(p)), prog_public(p), prog_main(p))",
  )
  let _ = def(
    "transf_globvar",
    "∀ transf_var : (Positive, V) -> Res[W], ∀ i : Positive, ∀ g : Globvar[V], transf_globvar(transf_var, i, g) == bind(transf_var(i, gvar_info(g)), (info1 : W) => OK(Mkglobvar(info1, gvar_init(g), gvar_readonly(g), gvar_volatile(g))))",
  )
  let in_function = @lib.coq_string("In function ")
  let in_variable = @lib.coq_string("In variable ")
  let colon = @lib.coq_string(": ")
  let globdefs_th = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
    tm(
      "(transf_globdefs : ((Positive, A) -> Res[B], (Positive, V) -> Res[W], List[(Positive, Globdef[A, V])]) -> Res[List[(Positive, Globdef[B, W])]])(transf_fun, transf_var, NIL) == OK(NIL) && transf_globdefs(transf_fun, transf_var, CONS(h, t)) == (match h { (id, Gfun(f)) => (match transf_fun(id, f) { Error(m) => Error(CONS(MSG(\{in_function}), CONS(CTX(id), CONS(MSG(\{colon}), m)))); OK(tf) => bind(transf_globdefs(transf_fun, transf_var, t), (tl : List[(Positive, Globdef[B, W])]) => OK(CONS((id, Gfun(tf)), tl))) }); (id, Gvar(v)) => (match transf_globvar(transf_var, id, v) { Error(m) => Error(CONS(MSG(\{in_variable}), CONS(CTX(id), CONS(MSG(\{colon}), m)))); OK(tv) => bind(transf_globdefs(transf_fun, transf_var, t), (tl : List[(Positive, Globdef[B, W])]) => OK(CONS((id, Gvar(tv)), tl))) }) })",
    ),
  ) catch {
    e => raise Failure("compcert/common: defining transf_globdefs: " + e.to_string())
  }
  record("transf_globdefs", globdefs_th, kind="definition")
  let _ = def(
    "transform_partial_program2",
    "∀ transf_fun : (Positive, A) -> Res[B], ∀ transf_var : (Positive, V) -> Res[W], ∀ p : Program[A, V], transform_partial_program2(transf_fun, transf_var, p) == bind(transf_globdefs(transf_fun, transf_var, prog_defs(p)), (gl : List[(Positive, Globdef[B, W])]) => OK(Mkprogram(gl, prog_public(p), prog_main(p))))",
  )
  let _ = def(
    "transform_partial_program",
    "∀ transf_fun : (A) -> Res[B], ∀ p : Program[A, V], transform_partial_program(transf_fun, p) == transform_partial_program2((i : Positive) => (f : A) => transf_fun(f), (i : Positive) => (v : V) => (OK(v) : Res[V]), p)",
  )
}

///|
fn prove_ast_programs() -> Unit raise {
  let fv = "∀ p : Program[F, V], "
  let defmap = thm("prog_defmap")
  let names = thm("prog_defs_names")
  let _ = lemma(
    "in_prog_defmap",
    fv + "∀ id : Positive, ∀ g : Globdef[F, V], ptree_get(id, prog_defmap(p)) == SOME(g) → MEM((id, g), prog_defs(p))",
    seq([rw([defmap]), meson([thm("ptree_in_of_list")])]),
  )
  let _ = lemma(
    "prog_defmap_dom",
    fv + "∀ id : Positive, MEM(id, prog_defs_names(p)) → (∃ g : Globdef[F, V], ptree_get(id, prog_defmap(p)) == SOME(g))",
    seq([rw([defmap, names]), meson([thm("ptree_of_list_dom")])]),
  )
  let _ = lemma(
    "prog_defmap_unique",
    fv + "∀ defs1 : List[(Positive, Globdef[F, V])], ∀ id : Positive, ∀ g : Globdef[F, V], ∀ defs2 : List[(Positive, Globdef[F, V])], prog_defs(p) == APPEND(defs1, CONS((id, g), defs2)) → !MEM(id, MAP(FST, defs2)) → ptree_get(id, prog_defmap(p)) == SOME(g)",
    seq([strip(), asm_simp([defmap, thm("ptree_of_list_unique")])]),
  )
  let _ = lemma(
    "prog_defmap_norepet",
    fv + "∀ id : Positive, ∀ g : Globdef[F, V], list_norepet(prog_defs_names(p)) → MEM((id, g), prog_defs(p)) → ptree_get(id, prog_defmap(p)) == SOME(g)",
    seq([rw([defmap, names]), meson([thm("ptree_of_list_norepet")])]),
  )
  // Coq's assertion EQ: with total functions, transf_globdefs is MAP
  let globdefs_ok = lemma(
    "transf_globdefs_ok",
    "∀ transf_fun : (A) -> B, ∀ l : List[(Positive, Globdef[A, V])], transf_globdefs((i : Positive) => (f : A) => (OK(transf_fun(f)) : Res[B]), (i : Positive) => (v : V) => (OK(v) : Res[V]), l) == OK(MAP((idg : (Positive, Globdef[A, V])) => transform_program_globdef(transf_fun, idg), l))",
    seq([
      @tactics.gen_tac,
      @lists.list_induct_tac,
      rw([thm("transf_globdefs"), @lists.thm("MAP")]),
      @tactics.struct_cases_tac(@bool.ispec(tm("(h : (Positive, Globdef[A, V]))"), @pair.thm("PAIR_SURJECTIVE"))),
      @tactics.struct_cases_tac(@bool.ispec(tm("(y : Globdef[A, V])"), @ind_types.cases("globdef"))),
      @tactics.try_tac(@tactics.struct_cases_tac(@bool.ispec(tm("(a : Globvar[V])"), @ind_types.cases("globvar")))),
      asm_rw([
        thm("transform_program_globdef"),
        thm("transf_globvar"),
        thm("gvar_info"),
        thm("gvar_init"),
        thm("gvar_readonly"),
        thm("gvar_volatile"),
        thm("bind"),
      ]),
    ]),
  )
  let _ = lemma(
    "transform_program_partial_program",
    "∀ transf_fun : (A) -> B, ∀ p : Program[A, V], transform_partial_program((f : A) => (OK(transf_fun(f)) : Res[B]), p) == OK(transform_program(transf_fun, p))",
    rw([
      thm("transform_partial_program"),
      thm("transform_partial_program2"),
      globdefs_ok,
      thm("bind"),
      thm("transform_program"),
    ]),
  )
}

///|
/// AST.v lines 458-799: external functions, function definitions, register
/// pairs, and the arguments and results of builtin functions.
///
/// Differences from Coq:
/// - external_function_eq, eq_builtin_arg and eq_builtin_res are HOL's
///   equality and are not ported; Coq's `string` is `List[Char]`.
/// - Coq's `_ =>` arms (ef_reloads, globals_of_builtin_arg,
///   params_of_builtin_arg) are written out, one equation per constructor.
/// - globals_of_builtin_args and params_of_builtin_args are Coq's
///   List.fold_right written as recursion over the list.
/// - The transformations and maps take Coq's section variables as their
///   first arguments: transf_fundef(transf, fd), map_rpair(f, p), and so on.
fn define_ast_external() -> Unit raise {
  let _ = datatype(
    "external_function",
    "enum External_function { EF_external(List[Char], Signature); EF_builtin(List[Char], Signature); EF_runtime(List[Char], Signature); EF_vload(Memory_chunk); EF_vstore(Memory_chunk); EF_malloc; EF_free; EF_memcpy(Int, Int); EF_annot(Positive, List[Char], List[Typ]); EF_annot_val(Positive, List[Char], Typ); EF_inline_asm(List[Char], Signature, List[List[Char]]); EF_debug(Positive, Positive, List[Typ]) }",
  )
  let sg = (args : String, res : String) => "Mksignature(\{args}, \{res}, cc_default)"
  let _ = def(
    "ef_sig",
    "(ef_sig : (External_function) -> Signature)(EF_external(name, sg)) == sg && ef_sig(EF_builtin(name, sg)) == sg && ef_sig(EF_runtime(name, sg)) == sg && ef_sig(EF_vload(chunk)) == \{sg("CONS(Xptr, NIL)", "xtype_of_chunk(chunk)")} && ef_sig(EF_vstore(chunk)) == \{sg("CONS(Xptr, CONS(xtype_of_chunk(chunk), NIL))", "Xvoid")} && ef_sig(EF_malloc) == \{sg("CONS(xsize_t, NIL)", "Xptr")} && ef_sig(EF_free) == \{sg("CONS(Xptr, NIL)", "Xvoid")} && ef_sig(EF_memcpy(sz, al)) == \{sg("CONS(Xptr, CONS(Xptr, NIL))", "Xvoid")} && ef_sig(EF_annot(kind, text, targs)) == \{sg("MAP(inj_type, targs)", "Xvoid")} && ef_sig(EF_annot_val(kind, text, targ)) == \{sg("CONS(inj_type(targ), NIL)", "inj_type(targ)")} && ef_sig(EF_inline_asm(text, sg, clob)) == sg && ef_sig(EF_debug(kind, txt, targs)) == \{sg("MAP(inj_type, targs)", "Xvoid")}",
  )
  let _ = def(
    "ef_inline",
    "(ef_inline : (External_function) -> Bool)(EF_external(name, sg)) == F && ef_inline(EF_builtin(name, sg)) == T && ef_inline(EF_runtime(name, sg)) == F && ef_inline(EF_vload(chunk)) == T && ef_inline(EF_vstore(chunk)) == T && ef_inline(EF_malloc) == F && ef_inline(EF_free) == F && ef_inline(EF_memcpy(sz, al)) == T && ef_inline(EF_annot(kind, text, targs)) == T && ef_inline(EF_annot_val(kind, text, targ)) == T && ef_inline(EF_inline_asm(text, sg, clob)) == T && ef_inline(EF_debug(kind, txt, targs)) == T",
  )
  let _ = def(
    "ef_reloads",
    "(ef_reloads : (External_function) -> Bool)(EF_external(name, sg)) == T && ef_reloads(EF_builtin(name, sg)) == T && ef_reloads(EF_runtime(name, sg)) == T && ef_reloads(EF_vload(chunk)) == T && ef_reloads(EF_vstore(chunk)) == T && ef_reloads(EF_malloc) == T && ef_reloads(EF_free) == T && ef_reloads(EF_memcpy(sz, al)) == T && ef_reloads(EF_annot(kind, text, targs)) == F && ef_reloads(EF_annot_val(kind, text, targ)) == T && ef_reloads(EF_inline_asm(text, sg, clob)) == T && ef_reloads(EF_debug(kind, txt, targs)) == F",
  )
  let _ = datatype("fundef", "enum Fundef { Internal(F); External(External_function) }")
  let _ = def(
    "transf_fundef",
    "(transf_fundef : ((A) -> B, Fundef[A]) -> Fundef[B])(transf, Internal(f)) == Internal(transf(f)) && transf_fundef(transf, External(ef)) == External(ef)",
  )
  let _ = def(
    "transf_partial_fundef",
    "(transf_partial_fundef : ((A) -> Res[B], Fundef[A]) -> Res[Fundef[B]])(transf_partial, Internal(f)) == bind(transf_partial(f), (f1 : B) => OK(Internal(f1))) && transf_partial_fundef(transf_partial, External(ef)) == OK(External(ef))",
  )
  let _ = datatype("rpair", "enum Rpair { One(A); Twolong(A, A) }")
  let _ = def(
    "typ_rpair",
    "(typ_rpair : ((A) -> Typ, Rpair[A]) -> Typ)(typ_of, One(r)) == typ_of(r) && typ_rpair(typ_of, Twolong(rhi, rlo)) == Tlong",
  )
  let _ = def(
    "map_rpair",
    "(map_rpair : ((A) -> B, Rpair[A]) -> Rpair[B])(f, One(r)) == One(f(r)) && map_rpair(f, Twolong(rhi, rlo)) == Twolong(f(rhi), f(rlo))",
  )
  let _ = def(
    "regs_of_rpair",
    "(regs_of_rpair : (Rpair[A]) -> List[A])(One(r)) == CONS(r, NIL) && regs_of_rpair(Twolong(rhi, rlo)) == CONS(rhi, CONS(rlo, NIL))",
  )
  let _ = def(
    "regs_of_rpairs",
    "(regs_of_rpairs : (List[Rpair[A]]) -> List[A])(NIL) == NIL && regs_of_rpairs(CONS(p, l)) == APPEND(regs_of_rpair(p), regs_of_rpairs(l))",
  )
  let _ = def(
    "forall_rpair",
    "(forall_rpair : ((A) -> Bool, Rpair[A]) -> Bool)(P, One(r)) == P(r) && forall_rpair(P, Twolong(rhi, rlo)) == (P(rhi) && P(rlo))",
  )
  let _ = datatype(
    "builtin_arg",
    "enum Builtin_arg { BA(A); BA_int(Word[32]); BA_long(Word[64]); BA_float(Word[64]); BA_single(Word[32]); BA_loadstack(Memory_chunk, Word[64]); BA_addrstack(Word[64]); BA_loadglobal(Memory_chunk, Positive, Word[64]); BA_addrglobal(Positive, Word[64]); BA_splitlong(Builtin_arg, Builtin_arg); BA_addptr(Builtin_arg, Builtin_arg) }",
  )
  let _ = datatype("builtin_res", "enum Builtin_res { BR(A); BR_none; BR_splitlong(Builtin_res, Builtin_res) }")
  let _ = def(
    "globals_of_builtin_arg",
    "(globals_of_builtin_arg : (Builtin_arg[A]) -> List[Positive])(BA(x)) == NIL && globals_of_builtin_arg(BA_int(n)) == NIL && globals_of_builtin_arg(BA_long(n1)) == NIL && globals_of_builtin_arg(BA_float(n1)) == NIL && globals_of_builtin_arg(BA_single(n)) == NIL && globals_of_builtin_arg(BA_loadstack(chunk, ofs)) == NIL && globals_of_builtin_arg(BA_addrstack(ofs)) == NIL && globals_of_builtin_arg(BA_loadglobal(chunk, id, ofs)) == CONS(id, NIL) && globals_of_builtin_arg(BA_addrglobal(id, ofs)) == CONS(id, NIL) && globals_of_builtin_arg(BA_splitlong(hi, lo)) == APPEND(globals_of_builtin_arg(hi), globals_of_builtin_arg(lo)) && globals_of_builtin_arg(BA_addptr(a1, a2)) == APPEND(globals_of_builtin_arg(a1), globals_of_builtin_arg(a2))",
  )
  let _ = def(
    "globals_of_builtin_args",
    "(globals_of_builtin_args : (List[Builtin_arg[A]]) -> List[Positive])(NIL) == NIL && globals_of_builtin_args(CONS(a, al)) == APPEND(globals_of_builtin_arg(a), globals_of_builtin_args(al))",
  )
  let _ = def(
    "params_of_builtin_arg",
    "(params_of_builtin_arg : (Builtin_arg[A]) -> List[A])(BA(x)) == CONS(x, NIL) && params_of_builtin_arg(BA_int(n)) == NIL && params_of_builtin_arg(BA_long(n1)) == NIL && params_of_builtin_arg(BA_float(n1)) == NIL && params_of_builtin_arg(BA_single(n)) == NIL && params_of_builtin_arg(BA_loadstack(chunk, ofs)) == NIL && params_of_builtin_arg(BA_addrstack(ofs)) == NIL && params_of_builtin_arg(BA_loadglobal(chunk, id, ofs)) == NIL && params_of_builtin_arg(BA_addrglobal(id, ofs)) == NIL && params_of_builtin_arg(BA_splitlong(hi, lo)) == APPEND(params_of_builtin_arg(hi), params_of_builtin_arg(lo)) && params_of_builtin_arg(BA_addptr(a1, a2)) == APPEND(params_of_builtin_arg(a1), params_of_builtin_arg(a2))",
  )
  let _ = def(
    "params_of_builtin_args",
    "(params_of_builtin_args : (List[Builtin_arg[A]]) -> List[A])(NIL) == NIL && params_of_builtin_args(CONS(a, al)) == APPEND(params_of_builtin_arg(a), params_of_builtin_args(al))",
  )
  let _ = def(
    "params_of_builtin_res",
    "(params_of_builtin_res : (Builtin_res[A]) -> List[A])(BR(x)) == CONS(x, NIL) && params_of_builtin_res(BR_none) == NIL && params_of_builtin_res(BR_splitlong(hi, lo)) == APPEND(params_of_builtin_res(hi), params_of_builtin_res(lo))",
  )
  let _ = def(
    "map_builtin_arg",
    "(map_builtin_arg : ((A) -> B, Builtin_arg[A]) -> Builtin_arg[B])(f, BA(x)) == BA(f(x)) && map_builtin_arg(f, BA_int(n)) == BA_int(n) && map_builtin_arg(f, BA_long(n1)) == BA_long(n1) && map_builtin_arg(f, BA_float(n1)) == BA_float(n1) && map_builtin_arg(f, BA_single(n)) == BA_single(n) && map_builtin_arg(f, BA_loadstack(chunk, ofs)) == BA_loadstack(chunk, ofs) && map_builtin_arg(f, BA_addrstack(ofs)) == BA_addrstack(ofs) && map_builtin_arg(f, BA_loadglobal(chunk, id, ofs)) == BA_loadglobal(chunk, id, ofs) && map_builtin_arg(f, BA_addrglobal(id, ofs)) == BA_addrglobal(id, ofs) && map_builtin_arg(f, BA_splitlong(hi, lo)) == BA_splitlong(map_builtin_arg(f, hi), map_builtin_arg(f, lo)) && map_builtin_arg(f, BA_addptr(a1, a2)) == BA_addptr(map_builtin_arg(f, a1), map_builtin_arg(f, a2))",
  )
  let _ = def(
    "map_builtin_res",
    "(map_builtin_res : ((A) -> B, Builtin_res[A]) -> Builtin_res[B])(f, BR(x)) == BR(f(x)) && map_builtin_res(f, BR_none) == BR_none && map_builtin_res(f, BR_splitlong(hi, lo)) == BR_splitlong(map_builtin_res(f, hi), map_builtin_res(f, lo))",
  )
  let _ = datatype(
    "builtin_arg_constraint",
    "enum Builtin_arg_constraint { OK_default; OK_const; OK_addrstack; OK_addressing; OK_all }",
  )
}

///|
fn prove_ast_external() -> Unit raise {
  let mem = @lists.thm("MEM")
  let rpairs = thm("regs_of_rpairs")
  let _ = lemma(
    "in_regs_of_rpairs",
    "∀ x : A, ∀ p : Rpair[A], MEM(x, regs_of_rpair(p)) → (∀ l : List[Rpair[A]], MEM(p, l) → MEM(x, regs_of_rpairs(l)))",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      @tactics.disch_tac,
      @lists.list_induct_tac,
      rw([mem, rpairs, @lists.thm("MEM_APPEND")]),
      meson([]),
    ]),
  )
  let _ = lemma(
    "in_regs_of_rpairs_inv",
    "∀ x : A, ∀ l : List[Rpair[A]], MEM(x, regs_of_rpairs(l)) → (∃ p : Rpair[A], MEM(p, l) && MEM(x, regs_of_rpair(p)))",
    seq([@tactics.gen_tac, @lists.list_induct_tac, rw([mem, rpairs, @lists.thm("MEM_APPEND")]), meson([])]),
  )
}

// Ctypes.v, field lookup, access modes, ranks and program construction.
// See ctypes.mbt for the license, representation and deferred proofs.

///|
fn define_ctypes_fields() -> Unit raise {
  let env = "(env : Ctypes_composite_env)"
  let members = "(NIL : Ctypes_members)"
  let id = "(id : Positive)"
  let pos = "(pos : Int)"
  let unknown = "Error(CONS(MSG(\{@lib.coq_string("Unknown field ")}), CONS(CTX(id), NIL)))"
  rec_def(
    "ctypes_field_type", @ind_types.thm("list_RECURSION"),
    (
      $|ctypes_field_type(\{id}, \{members}) == \{unknown} &&
      $|ctypes_field_type(id, CONS(m, ms)) ==
      $|  (if id == ctypes_name_member(m) { OK(ctypes_type_member(m)) } else { ctypes_field_type(id, ms) })
    ),
  )
  rec_def(
    "ctypes_field_offset_rec", @ind_types.thm("list_RECURSION"),
    (
      $|(ctypes_field_offset_rec : (Ctypes_composite_env, Positive, Ctypes_members, Int) -> Res[(Int, Ctypes_bitfield)])(env, id, NIL, pos) == \{unknown} &&
      $|ctypes_field_offset_rec(env, id, CONS(m, ms), pos) ==
      $|  (if id == ctypes_name_member(m) { ctypes_layout_field(env, pos, m) }
      $|   else { ctypes_field_offset_rec(env, id, ms, ctypes_next_field(env, pos, m)) })
    ),
  )
  def(
    "ctypes_field_offset",
    "∀ env : Ctypes_composite_env, ∀ id : Positive, ∀ ms : Ctypes_members, ctypes_field_offset(env, id, ms) == ctypes_field_offset_rec(env, id, ms, int_of_num(0))",
  )
  def(
    "ctypes_field_zero_or_padding",
    (
      #|ctypes_field_zero_or_padding(Ctypes_Member_plain(id, t)) == F &&
      #|ctypes_field_zero_or_padding(Ctypes_Member_bitfield(id, sz, sg, a, w, p)) == (w <= int_of_num(0) || p)
    ),
  )
  let layouts = "List[(Positive, Int, Ctypes_bitfield)]"
  rec_def(
    "ctypes_layout_struct_rec", @ind_types.thm("list_RECURSION"),
    (
      $|ctypes_layout_struct_rec(\{env}, \{members}, (acc : \{layouts}), \{pos}) == OK(acc) &&
      $|ctypes_layout_struct_rec(env, CONS(m, ms), acc, pos) ==
      $|  (if ctypes_field_zero_or_padding(m) {
      $|    ctypes_layout_struct_rec(env, ms, acc, ctypes_next_field(env, pos, m))
      $|  } else {
      $|    bind2(ctypes_layout_field(env, pos, m), (p : Int) => (b : Ctypes_bitfield) =>
      $|      ctypes_layout_struct_rec(env, ms, CONS((ctypes_name_member(m), p, b), acc), ctypes_next_field(env, pos, m)))
      $|  })
    ),
  )
  def(
    "ctypes_layout_struct",
    "∀ env : Ctypes_composite_env, ∀ ms : Ctypes_members, ctypes_layout_struct(env, ms) == ctypes_layout_struct_rec(env, ms, NIL, int_of_num(0))",
  )
  rec_def(
    "ctypes_union_field_offset", @ind_types.thm("list_RECURSION"),
    (
      $|(ctypes_union_field_offset : (Ctypes_composite_env, Positive, Ctypes_members) -> Res[(Int, Ctypes_bitfield)])(env, id, NIL) == \{unknown} &&
      $|ctypes_union_field_offset(env, id, CONS(m, ms)) ==
      $|  (if id == ctypes_name_member(m) { ctypes_layout_field(env, int_of_num(0), m) }
      $|   else { ctypes_union_field_offset(env, id, ms) })
    ),
  )
}

///|
fn define_ctypes_access() -> Unit raise {
  datatype(
    "ctypes_mode",
    (
      #|enum Ctypes_mode {
      #|  Ctypes_By_value(Memory_chunk);
      #|  Ctypes_By_reference;
      #|  Ctypes_By_copy;
      #|  Ctypes_By_nothing
      #|}
    ),
  )
  def(
    "ctypes_access_mode",
    (
      #|∀ ty : Ctypes_type, ctypes_access_mode(ty) == match ty {
      #|  Ctypes_Tint(Ctypes_I8, Ctypes_Signed, a) => Ctypes_By_value(Mint8signed);
      #|  Ctypes_Tint(Ctypes_I8, Ctypes_Unsigned, a) => Ctypes_By_value(Mint8unsigned);
      #|  Ctypes_Tint(Ctypes_I16, Ctypes_Signed, a) => Ctypes_By_value(Mint16signed);
      #|  Ctypes_Tint(Ctypes_I16, Ctypes_Unsigned, a) => Ctypes_By_value(Mint16unsigned);
      #|  Ctypes_Tint(Ctypes_I32, sg, a) => Ctypes_By_value(Mint32);
      #|  Ctypes_Tint(Ctypes_IBool, sg, a) => Ctypes_By_value(Mbool);
      #|  Ctypes_Tlong(sg, a) => Ctypes_By_value(Mint64);
      #|  Ctypes_Tfloat(Ctypes_F32, a) => Ctypes_By_value(Mfloat32);
      #|  Ctypes_Tfloat(Ctypes_F64, a) => Ctypes_By_value(Mfloat64);
      #|  Ctypes_Tvoid => Ctypes_By_nothing;
      #|  Ctypes_Tpointer(t, a) => Ctypes_By_value(mptr);
      #|  Ctypes_Tarray(t, n, a) => Ctypes_By_reference;
      #|  Ctypes_Tfunction(args, res, cc) => Ctypes_By_reference;
      #|  Ctypes_Tstruct(id, a) => Ctypes_By_copy;
      #|  Ctypes_Tunion(id, a) => Ctypes_By_copy
      #|}
    ),
  )
  def(
    "ctypes_type_is_volatile",
    (
      #|∀ ty : Ctypes_type, ctypes_type_is_volatile(ty) == match ctypes_access_mode(ty) {
      #|  Ctypes_By_value(chunk) => ctypes_attr_volatile(ctypes_attr_of_type(ty));
      #|  other => F
      #|}
    ),
  )
  let composite =
    "match ptree_get(id, env) { SOME(co) => min(int_of_num(8), ctypes_co_alignof(co)); NONE => int_of_num(1) }"
  rec_def(
    "ctypes_alignof_blockcopy", thm("ctypes_type_recursion"),
    (
      $|ctypes_alignof_blockcopy((env : Ctypes_composite_env), Ctypes_Tvoid) == int_of_num(1) &&
      $|ctypes_alignof_blockcopy(env, Ctypes_Tint(sz, sg, a)) == (match sz {
      $|  Ctypes_I8 => int_of_num(1); Ctypes_I16 => int_of_num(2);
      $|  Ctypes_I32 => int_of_num(4); Ctypes_IBool => int_of_num(1) }) &&
      $|ctypes_alignof_blockcopy(env, Ctypes_Tlong(sg, a)) == archi_align_int64 &&
      $|ctypes_alignof_blockcopy(env, Ctypes_Tfloat(fs, a)) == (match fs {
      $|  Ctypes_F32 => int_of_num(4); Ctypes_F64 => archi_align_float64 }) &&
      $|ctypes_alignof_blockcopy(env, Ctypes_Tpointer(t, a)) == (if archi_ptr64 { int_of_num(8) } else { int_of_num(4) }) &&
      $|ctypes_alignof_blockcopy(env, Ctypes_Tarray(t, n, a)) == ctypes_alignof_blockcopy(env, t) &&
      $|ctypes_alignof_blockcopy(env, Ctypes_Tfunction(args, res, cc)) == int_of_num(1) &&
      $|ctypes_alignof_blockcopy(env, Ctypes_Tstruct(id, a)) == (\{composite}) &&
      $|ctypes_alignof_blockcopy(env, Ctypes_Tunion(id, a)) == (\{composite})
    ),
  )
}

///|
fn define_ctypes_ranks_and_signatures() -> Unit raise {
  let composite = "match ptree_get(id, ce) { NONE => 0; SOME(co) => SUC(ctypes_co_rank(co)) }"
  rec_def(
    "ctypes_rank_type", thm("ctypes_type_recursion"),
    (
      $|ctypes_rank_type((ce : Ctypes_composite_env), Ctypes_Tvoid) == 0 &&
      $|ctypes_rank_type(ce, Ctypes_Tint(sz, sg, a)) == 0 &&
      $|ctypes_rank_type(ce, Ctypes_Tlong(sg, a)) == 0 &&
      $|ctypes_rank_type(ce, Ctypes_Tfloat(fs, a)) == 0 &&
      $|ctypes_rank_type(ce, Ctypes_Tpointer(t, a)) == 0 &&
      $|ctypes_rank_type(ce, Ctypes_Tarray(t, n, a)) == SUC(ctypes_rank_type(ce, t)) &&
      $|ctypes_rank_type(ce, Ctypes_Tfunction(args, res, cc)) == 0 &&
      $|ctypes_rank_type(ce, Ctypes_Tstruct(id, a)) == (\{composite}) &&
      $|ctypes_rank_type(ce, Ctypes_Tunion(id, a)) == (\{composite})
    ),
  )
  rec_def(
    "ctypes_rank_members", @ind_types.thm("list_RECURSION"),
    (
      #|ctypes_rank_members((ce : Ctypes_composite_env), (NIL : Ctypes_members)) == 0 &&
      #|ctypes_rank_members(ce, CONS(m, ms)) == (match m {
      #|  Ctypes_Member_plain(id, t) => MAX(ctypes_rank_type(ce, t), ctypes_rank_members(ce, ms));
      #|  Ctypes_Member_bitfield(id, sz, sg, a, w, p) => ctypes_rank_members(ce, ms)
      #|})
    ),
  )
  def(
    "ctypes_type_of_params",
    "∀ params : List[(Positive, Ctypes_type)], ctypes_type_of_params(params) == MAP(SND, params)",
  )
  def(
    "ctypes_typ_of_type",
    (
      #|∀ t : Ctypes_type, ctypes_typ_of_type(t) == match t {
      #|  Ctypes_Tvoid => Tint;
      #|  Ctypes_Tint(sz, sg, a) => Tint;
      #|  Ctypes_Tlong(sg, a) => Tlong;
      #|  Ctypes_Tfloat(Ctypes_F32, a) => Tsingle;
      #|  Ctypes_Tfloat(Ctypes_F64, a) => Tfloat;
      #|  other => tptr
      #|}
    ),
  )
  def(
    "ctypes_argtype_of_type",
    (
      #|∀ t : Ctypes_type, ctypes_argtype_of_type(t) == match t {
      #|  Ctypes_Tvoid => Xvoid;
      #|  Ctypes_Tint(Ctypes_I32, sg, a) => Xint;
      #|  Ctypes_Tint(Ctypes_I8, Ctypes_Signed, a) => Xint8signed;
      #|  Ctypes_Tint(Ctypes_I8, Ctypes_Unsigned, a) => Xint8unsigned;
      #|  Ctypes_Tint(Ctypes_I16, Ctypes_Signed, a) => Xint16signed;
      #|  Ctypes_Tint(Ctypes_I16, Ctypes_Unsigned, a) => Xint16unsigned;
      #|  Ctypes_Tint(Ctypes_IBool, sg, a) => Xbool;
      #|  Ctypes_Tlong(sg, a) => Xlong;
      #|  Ctypes_Tfloat(Ctypes_F32, a) => Xsingle;
      #|  Ctypes_Tfloat(Ctypes_F64, a) => Xfloat;
      #|  other => Xptr
      #|}
    ),
  )
  def(
    "ctypes_rettype_of_type",
    (
      #|∀ t : Ctypes_type, ctypes_rettype_of_type(t) == match t {
      #|  Ctypes_Tarray(elt, n, a) => Xvoid;
      #|  Ctypes_Tfunction(args, res, cc) => Xvoid;
      #|  Ctypes_Tstruct(id, a) => Xvoid;
      #|  Ctypes_Tunion(id, a) => Xvoid;
      #|  other => ctypes_argtype_of_type(other)
      #|}
    ),
  )
  def(
    "ctypes_signature_of_type",
    (
      #|∀ args : List[Ctypes_type], ∀ res : Ctypes_type, ∀ cc : Calling_convention,
      #|ctypes_signature_of_type(args, res, cc) == Mksignature(MAP(ctypes_argtype_of_type, args), ctypes_rettype_of_type(res), cc)
    ),
  )
}

///|
fn define_ctypes_composite_env() -> Unit raise {
  def(
    "ctypes_sizeof_composite",
    (
      #|ctypes_sizeof_composite((env : Ctypes_composite_env), Ctypes_Struct, (ms : Ctypes_members)) == ctypes_sizeof_struct(env, ms) &&
      #|ctypes_sizeof_composite(env, Ctypes_Union, ms) == ctypes_sizeof_union(env, ms)
    ),
  )
  let env = "(env : Ctypes_composite_env)"
  let ms = "(ms : Ctypes_members)"
  let zero = "int_of_num(0)"
  let eight = "int_of_num(8)"
  let bits = "ctypes_bitsizeof_struct(\{env}, \{zero}, \{ms})"
  lemma(
    "ctypes_sizeof_composite_pos",
    "∀ env : Ctypes_composite_env, ∀ su : Ctypes_struct_or_union, ∀ ms : Ctypes_members, \{zero} <= ctypes_sizeof_composite(env, su, ms)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.thenl(cases_on("(su : Ctypes_struct_or_union)", "ctypes_struct_or_union"), @list.List([
        seq([
          rw([thm("ctypes_sizeof_composite"), thm("ctypes_sizeof_struct"), thm("ctypes_bytes_of_bits")]),
          have("\{zero} <= \{bits}", @tactics.match_accept_tac(thm("ctypes_bitsizeof_struct_incr"))),
          have("\{zero} < \{eight}", @int.int_arith_tac),
          asm_simp([thm("zdiv_pos")]),
          @tactics.match_mp_tac(@int.thm("INT_LE_DIV")),
          @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))),
          @int.int_arith_tac,
        ]),
        rw([thm("ctypes_sizeof_composite"), thm("ctypes_sizeof_union_pos")]),
      ])),
    ]),
  )
  rec_def(
    "ctypes_complete_members", @ind_types.thm("list_RECURSION"),
    (
      $|ctypes_complete_members(\{env}, (NIL : Ctypes_members)) == T &&
      $|ctypes_complete_members(env, CONS(m, ms)) == (ctypes_complete_type(env, ctypes_type_member(m)) && ctypes_complete_members(env, ms))
    ),
  )
  let quantifiers =
    "∀ env : Ctypes_composite_env, ∀ su : Ctypes_struct_or_union, ∀ ms : Ctypes_members, ∀ a : Ctypes_attr"
  let size = "ctypes_sizeof_composite(env, su, ms)"
  let alignment = "ctypes_align_attr(a, ctypes_alignof_composite(env, ms))"
  let padded = "align(\{size}, \{alignment})"
  lemma(
    "ctypes_composite_of_def_obligation_1",
    "\{quantifiers}, \{padded} >= \{zero}",
    meson([
      thm("ctypes_sizeof_composite_pos"), thm("ctypes_alignof_composite_pos"),
      thm("align_le"), @int.int_arith(tm("∀ x : Int, ∀ y : Int, \{zero} <= x → x <= y → y >= \{zero}")),
    ]),
  )
  lemma(
    "ctypes_composite_of_def_obligation_2",
    "∀ env : Ctypes_composite_env, ∀ ms : Ctypes_members, ∀ a : Ctypes_attr, ∃ n : Num, \{alignment} == two_power_nat(n)",
    meson([thm("ctypes_align_attr_two_p"), thm("ctypes_alignof_composite_two_p")]),
  )
  lemma(
    "ctypes_composite_of_def_obligation_3",
    "\{quantifiers}, divides(\{alignment}, \{padded})",
    meson([thm("align_divides"), thm("ctypes_alignof_composite_pos")]),
  )
  lemma(
    "ctypes_composite_of_def_wf",
    "\{quantifiers}, ctypes_composite_wf(\{padded}, \{alignment})",
    rw([
      thm("ctypes_composite_wf"), thm("ctypes_composite_of_def_obligation_1"),
      thm("ctypes_composite_of_def_obligation_2"), thm("ctypes_composite_of_def_obligation_3"),
    ]),
  )
  let duplicate = @lib.coq_string("Multiple definitions of struct or union ")
  let incomplete = @lib.coq_string("Incomplete struct or union ")
  def(
    "ctypes_composite_of_def",
    (
      $|∀ env : Ctypes_composite_env, ∀ id : Positive, ∀ su : Ctypes_struct_or_union, ∀ ms : Ctypes_members, ∀ a : Ctypes_attr,
      $|ctypes_composite_of_def(env, id, su, ms, a) == match ptree_get(id, env) {
      $|  SOME(co) => Error(CONS(MSG(\{duplicate}), CONS(CTX(id), NIL)));
      $|  NONE => if ctypes_complete_members(env, ms) {
      $|    OK(Ctypes_Build_composite(su, ms, a, \{padded}, \{alignment}, ctypes_rank_members(env, ms)))
      $|  } else { Error(CONS(MSG(\{incomplete}), CONS(CTX(id), NIL))) }
      $|}
    ),
  )
  // Expose the data of the successful construction via the proved subtype invariant.
  lemma(
    "ctypes_composite_of_def_fields",
    (
      $|\{quantifiers},
      $|  ctypes_co_sizeof(Ctypes_Build_composite(su, ms, a, \{padded}, \{alignment}, ctypes_rank_members(env, ms))) == \{padded} &&
      $|  ctypes_co_alignof(Ctypes_Build_composite(su, ms, a, \{padded}, \{alignment}, ctypes_rank_members(env, ms))) == \{alignment}
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.mp_tac(specialize(thm("ctypes_mk_composite_fields"), [
        "(su : Ctypes_struct_or_union)", ms, "(a : Ctypes_attr)", padded, alignment, "ctypes_rank_members(env, ms)",
      ])),
      rw([thm("ctypes_composite_of_def_wf")]),
      meson([]),
    ]),
  )
  rec_def(
    "ctypes_add_composite_definitions", @ind_types.thm("list_RECURSION"),
    (
      $|ctypes_add_composite_definitions(\{env}, (NIL : List[Ctypes_composite_definition])) == OK(env) &&
      $|ctypes_add_composite_definitions(env, CONS(d, ds)) == (match d {
      $|  Ctypes_Composite(id, su, ms, a) => bind(ctypes_composite_of_def(env, id, su, ms, a), (co : Ctypes_composite) =>
      $|    ctypes_add_composite_definitions(ptree_set(id, co, env), ds))
      $|})
    ),
  )
  def(
    "ctypes_build_composite_env",
    "∀ ds : List[Ctypes_composite_definition], ctypes_build_composite_env(ds) == ctypes_add_composite_definitions(ptree_empty, ds)",
  )
  def(
    "ctypes_composite_consistent",
    (
      #|∀ env : Ctypes_composite_env, ∀ co : Ctypes_composite,
      #|ctypes_composite_consistent(env, co) ==
      #|  (ctypes_complete_members(env, ctypes_co_members(co)) &&
      #|   ctypes_co_alignof(co) == ctypes_align_attr(ctypes_co_attr(co), ctypes_alignof_composite(env, ctypes_co_members(co))) &&
      #|   ctypes_co_sizeof(co) == align(ctypes_sizeof_composite(env, ctypes_co_su(co), ctypes_co_members(co)), ctypes_co_alignof(co)) &&
      #|   ctypes_co_rank(co) == ctypes_rank_members(env, ctypes_co_members(co)))
    ),
  )
  for field in [
    ("complete", "ctypes_complete_members(env, ctypes_co_members(co))"),
    ("alignof", "ctypes_co_alignof(co) == ctypes_align_attr(ctypes_co_attr(co), ctypes_alignof_composite(env, ctypes_co_members(co)))"),
    ("sizeof", "ctypes_co_sizeof(co) == align(ctypes_sizeof_composite(env, ctypes_co_su(co), ctypes_co_members(co)), ctypes_co_alignof(co))"),
    ("rank", "ctypes_co_rank(co) == ctypes_rank_members(env, ctypes_co_members(co))"),
  ] {
    let (name, fact) = field
    lemma(
      "ctypes_co_consistent_" + name,
      "∀ env : Ctypes_composite_env, ∀ co : Ctypes_composite, ctypes_composite_consistent(env, co) → \{fact}",
      seq([rw([thm("ctypes_composite_consistent")]), meson([])]),
    )
  }
  def(
    "ctypes_composite_env_consistent",
    (
      #|∀ env : Ctypes_composite_env, ctypes_composite_env_consistent(env) ==
      #|  (∀ id : Positive, ∀ co : Ctypes_composite, ptree_get(id, env) == SOME(co) → ctypes_composite_consistent(env, co))
    ),
  )
}

///|
fn define_ctypes_program() -> Unit raise {
  datatype(
    "ctypes_fundef",
    (
      #|enum Ctypes_fundef {
      #|  Ctypes_Internal(F);
      #|  Ctypes_External(External_function, List[Ctypes_type], Ctypes_type, Calling_convention)
      #|}
    ),
  )
  let defs = "List[(Positive, Globdef[Ctypes_fundef[F], Ctypes_type])]"
  let types = "List[Ctypes_composite_definition]"
  let env = "Ctypes_composite_env"
  let rep = "(\{defs}, List[Positive], Positive, \{types}, \{env})"
  let fields = "∀ ds : \{defs}, ∀ public : List[Positive], ∀ main : Positive, ∀ types : \{types}, ∀ ce : \{env}"
  let r = "ctypes_dest_program(p)"
  let pairs = [@pair.thm("FST"), @pair.thm("SND")]
  def(
    "ctypes_program_wf",
    "∀ types : \{types}, ∀ ce : \{env}, ctypes_program_wf(types, ce) == (ctypes_build_composite_env(types) == OK(ce))",
  )
  let exists = @tactics.prove(
    tm("∃ r : \{rep}, ctypes_program_wf(FST(SND(SND(SND(r)))), SND(SND(SND(SND(r)))))"),
    seq([
      @tactics.exists_tac(tm("((NIL : \{defs}), (NIL : List[Positive]), XH, (NIL : \{types}), (ptree_empty : \{env}))")),
      rw([thm("ctypes_program_wf"), thm("ctypes_build_composite_env"), thm("ctypes_add_composite_definitions")] + pairs),
    ]),
  )
  let tybij = @class.new_type_definition("ctypes_program", ("ctypes_abs_program", "ctypes_dest_program"), exists)
  record("ctypes_program_tybij", tybij, "datatype")
  def("ctypes_mk_program", "\{fields}, Ctypes_Build_program(ds, public, main, types, ce) == ctypes_abs_program((ds, public, main, types, ce))")
  def("ctypes_prog_defs", "∀ p : Ctypes_program[F], ctypes_prog_defs(p) == FST(\{r})")
  def("ctypes_prog_public", "∀ p : Ctypes_program[F], ctypes_prog_public(p) == FST(SND(\{r}))")
  def("ctypes_prog_main", "∀ p : Ctypes_program[F], ctypes_prog_main(p) == FST(SND(SND(\{r})))")
  def("ctypes_prog_types", "∀ p : Ctypes_program[F], ctypes_prog_types(p) == FST(SND(SND(SND(\{r}))))")
  def("ctypes_prog_comp_env", "∀ p : Ctypes_program[F], ctypes_prog_comp_env(p) == SND(SND(SND(SND(\{r}))))")
  let projections = ["defs", "public", "main", "types", "comp_env"].map(s => thm("ctypes_prog_" + s))
  let p = "Ctypes_Build_program(ds, public, main, types, ce)"
  let rep_id = @equal.gsym(@bool.conjunct2(tybij))
  lemma(
    "ctypes_mk_program_fields",
    (
      $|\{fields}, ctypes_program_wf(types, ce) →
      $|  ctypes_prog_defs(\{p}) == ds && ctypes_prog_public(\{p}) == public &&
      $|  ctypes_prog_main(\{p}) == main && ctypes_prog_types(\{p}) == types &&
      $|  ctypes_prog_comp_env(\{p}) == ce
    ),
    seq([
      strip(),
      have(
        "ctypes_dest_program(ctypes_abs_program(((ds : \{defs}), (public : List[Positive]), (main : Positive), (types : \{types}), (ce : \{env})))) == (ds, public, main, types, ce)",
        asm_rw([rep_id] + pairs),
      ),
      asm_rw(projections + [thm("ctypes_mk_program")] + pairs),
    ]),
  )
  lemma(
    "ctypes_prog_comp_env_eq",
    "∀ p : Ctypes_program[F], ctypes_build_composite_env(ctypes_prog_types(p)) == OK(ctypes_prog_comp_env(p))",
    seq([
      have("∀ p : Ctypes_program[F], ctypes_program_wf(ctypes_prog_types(p), ctypes_prog_comp_env(p))", seq([
        rw(projections),
        meson([tybij]),
      ])),
      meson([thm("ctypes_program_wf")]),
    ]),
  )
  def(
    "ctypes_program_of_program",
    (
      #|∀ p : Ctypes_program[F], ctypes_program_of_program(p) ==
      #|  Mkprogram(ctypes_prog_defs(p), ctypes_prog_public(p), ctypes_prog_main(p))
    ),
  )
  lemma(
    "ctypes_make_program_obligation_1",
    "∀ types : \{types}, ∀ ce : \{env}, ctypes_build_composite_env(types) == OK(ce) → ctypes_program_wf(types, ce)",
    rw([thm("ctypes_program_wf")]),
  )
  def(
    "ctypes_make_program",
    (
      $|∀ types : \{types}, ∀ ds : \{defs}, ∀ public : List[Positive], ∀ main : Positive,
      $|ctypes_make_program(types, ds, public, main) == match ctypes_build_composite_env(types) {
      $|  Error(e) => Error(e);
      $|  OK(ce) => OK(Ctypes_Build_program(ds, public, main, types, ce))
      $|}
    ),
  )
  lemma(
    "ctypes_make_program_comp_env",
    (
      $|\{fields}, ctypes_build_composite_env(types) == OK(ce) →
      $|  ctypes_prog_comp_env(Ctypes_Build_program(ds, public, main, types, ce)) == ce
    ),
    seq([
      strip(),
      have(
        "ctypes_program_wf((types : \{types}), (ce : \{env}))",
        seq([@tactics.match_mp_tac(thm("ctypes_make_program_obligation_1")), asm_rw([])]),
      ),
      asm_simp([thm("ctypes_mk_program_fields")]),
    ]),
  )
}

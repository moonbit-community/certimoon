// CompCert's cfrontend/Ctypes.v (v3.18), through line 1576.
//
// Original: Xavier Leroy, INRIA Paris-Rocquencourt. Copyright Institut
// National de Recherche en Informatique et en Automatique. Distributed
// under the GNU Lesser General Public License, version 2.1 or later (and,
// by CompCert, under the INRIA Non-Commercial License Agreement).
//
// HOL constructors are global. Every constructor in this file has the
// Ctypes_ prefix, including those that would collide with AST's Tint,
// Tlong, Tfloat, Internal and External. Other names use ctypes_.
// The attr record has datatype projections. Composite and program are
// subtypes of tuples, with projections and proof-field lemmas. Their
// Program Definition obligations are proved separately. The coercion
// program_of_program is an explicit function. Prop is Bool, including
// the four conjuncts and projections of composite_consistent. The LAYOUT
// section's env is an explicit leading argument where Coq uses it.
// CompCert's N and nat are Num. Z division is zdiv. The port uses the
// existing RV64 Archi, AST, PTree, Coqlib and Errors declarations.
// HOL helpers: ctypes_composite_wf and ctypes_program_wf, their _abs/_dest
// maps (ctypes_abs_composite, ctypes_dest_composite, ctypes_abs_program,
// ctypes_dest_program), _tybij theorems and constructor _fields lemmas.
// ctypes_composite_of_def_wf combines the three obligations, and
// ctypes_composite_of_def_fields specializes the constructor's size and
// alignment projections to that construction. ctypes_make_program_comp_env
// recovers the environment of the record built in make_program.
//
// Deferred:
// - intsize_eq, signedness_eq, floatsize_eq, attr_eq, type_eq, typelist_eq
//   and composite_def_eq use HOL equality.
// - sizeof_alignof_compat, layout_field_range, layout_field_alignment,
//   field_offset_rec_in_range, field_offset_in_range_gen,
//   field_offset_in_range, field_offset_no_overlap, field_offset_prefix,
//   field_offset_aligned_gen, field_offset_aligned,
//   union_field_offset_in_range_gen, union_field_offset_in_range,
//   alignof_blockcopy_1248, alignof_blockcopy_pos,
//   sizeof_alignof_blockcopy_compat, alignof_alignof_blockcopy_compat,
//   complete_member, add_composite_definitions_incr,
//   composite_of_def_consistent, build_composite_env_charact,
//   build_composite_env_domain, rank_type_members, rank_struct_member and
//   rank_union_member wait for the passes or semantics that use them.
// - ctypes_stability.mbt ports alignof_stable and sizeof_stable for Cshmgen,
//   along with the corresponding alignof_blockcopy fact.
// - Remaining STABILITY results: complete_type_stable, rank_type_stable,
//   alignof_composite_stable, next_field_stable, bitsizeof_struct_stable,
//   sizeof_union_stable, sizeof_composite_stable, complete_members_stable,
//   rank_members_stable, layout_field_stable, field_offset_stable and
//   union_field_offset_stable. The same applies to the dependent lemmas
//   composite_consistent_stable and build_composite_env_consistent.
// - ctypes_linking.mbt ports Linker_types, link_fundef, linkorder_fundef,
//   Linker_fundef and linkorder_program for Cshmgen's match_prog.
//   The other separate compilation results are deferred. This includes
//   check_compat_composite, filter_redefs,
//   link_composite_defs, link_composite_def_inv, Linker_composite_defs,
//   add_composite_definitions_append, composite_eq, composite_of_def_eq,
//   composite_consistent_unique, composite_of_def_stable,
//   link_add_composite_definitions, link_build_composite_env,
//   link_fundef_either, lift_option, link_program, Linker_program, and the match_program
//   definitions and proofs in LINK_MATCH_PROGRAM_GEN and LINK_MATCH_PROGRAM.

///|
fn define_ctypes_syntax() -> Unit raise {
  datatype("ctypes_signedness", "enum Ctypes_signedness { Ctypes_Signed; Ctypes_Unsigned }")
  datatype("ctypes_intsize", "enum Ctypes_intsize { Ctypes_I8; Ctypes_I16; Ctypes_I32; Ctypes_IBool }")
  datatype("ctypes_floatsize", "enum Ctypes_floatsize { Ctypes_F32; Ctypes_F64 }")
  datatype("ctypes_attr", "enum Ctypes_attr { Ctypes_mk_attr(Bool, Option[Num]) }")
  def("ctypes_attr_volatile", "ctypes_attr_volatile(Ctypes_mk_attr(v, a)) == v")
  def("ctypes_attr_alignas", "ctypes_attr_alignas(Ctypes_mk_attr(v, a)) == a")
  def("ctypes_noattr", "ctypes_noattr == Ctypes_mk_attr(F, NONE)")
  datatype(
    "ctypes_type",
    (
      #|enum Ctypes_type {
      #|  Ctypes_Tvoid;
      #|  Ctypes_Tint(Ctypes_intsize, Ctypes_signedness, Ctypes_attr);
      #|  Ctypes_Tlong(Ctypes_signedness, Ctypes_attr);
      #|  Ctypes_Tfloat(Ctypes_floatsize, Ctypes_attr);
      #|  Ctypes_Tpointer(Ctypes_type, Ctypes_attr);
      #|  Ctypes_Tarray(Ctypes_type, Int, Ctypes_attr);
      #|  Ctypes_Tfunction(List[Ctypes_type], Ctypes_type, Calling_convention);
      #|  Ctypes_Tstruct(Positive, Ctypes_attr);
      #|  Ctypes_Tunion(Positive, Ctypes_attr)
      #|}
    ),
  )
  def(
    "ctypes_attr_of_type",
    (
      #|ctypes_attr_of_type(Ctypes_Tvoid) == ctypes_noattr &&
      #|ctypes_attr_of_type(Ctypes_Tint(sz, sg, a)) == a &&
      #|ctypes_attr_of_type(Ctypes_Tlong(sg, a)) == a &&
      #|ctypes_attr_of_type(Ctypes_Tfloat(fs, a)) == a &&
      #|ctypes_attr_of_type(Ctypes_Tpointer(t, a)) == a &&
      #|ctypes_attr_of_type(Ctypes_Tarray(t, n, a)) == a &&
      #|ctypes_attr_of_type(Ctypes_Tfunction(args, res, cc)) == ctypes_noattr &&
      #|ctypes_attr_of_type(Ctypes_Tstruct(id, a)) == a &&
      #|ctypes_attr_of_type(Ctypes_Tunion(id, a)) == a
    ),
  )
  def(
    "ctypes_change_attributes",
    (
      #|(ctypes_change_attributes : ((Ctypes_attr) -> Ctypes_attr, Ctypes_type) -> Ctypes_type)(f, Ctypes_Tvoid) == Ctypes_Tvoid &&
      #|ctypes_change_attributes(f, Ctypes_Tint(sz, sg, a)) == Ctypes_Tint(sz, sg, f(a)) &&
      #|ctypes_change_attributes(f, Ctypes_Tlong(sg, a)) == Ctypes_Tlong(sg, f(a)) &&
      #|ctypes_change_attributes(f, Ctypes_Tfloat(fs, a)) == Ctypes_Tfloat(fs, f(a)) &&
      #|ctypes_change_attributes(f, Ctypes_Tpointer(t, a)) == Ctypes_Tpointer(t, f(a)) &&
      #|ctypes_change_attributes(f, Ctypes_Tarray(t, n, a)) == Ctypes_Tarray(t, n, f(a)) &&
      #|ctypes_change_attributes(f, Ctypes_Tfunction(args, res, cc)) == Ctypes_Tfunction(args, res, cc) &&
      #|ctypes_change_attributes(f, Ctypes_Tstruct(id, a)) == Ctypes_Tstruct(id, f(a)) &&
      #|ctypes_change_attributes(f, Ctypes_Tunion(id, a)) == Ctypes_Tunion(id, f(a))
    ),
  )
  def(
    "ctypes_remove_attributes",
    "∀ ty : Ctypes_type, ctypes_remove_attributes(ty) == ctypes_change_attributes((a : Ctypes_attr) => ctypes_noattr, ty)",
  )
  def(
    "ctypes_attr_union",
    (
      #|∀ a1 : Ctypes_attr, ∀ a2 : Ctypes_attr,
      #|ctypes_attr_union(a1, a2) == Ctypes_mk_attr(
      #|  ctypes_attr_volatile(a1) || ctypes_attr_volatile(a2),
      #|  match (ctypes_attr_alignas(a1), ctypes_attr_alignas(a2)) {
      #|    (NONE, al) => al;
      #|    (SOME(n), NONE) => SOME(n);
      #|    (SOME(n1), SOME(n2)) => SOME(MAX(n1, n2))
      #|  })
    ),
  )
  def(
    "ctypes_merge_attributes",
    "∀ ty : Ctypes_type, ∀ a : Ctypes_attr, ctypes_merge_attributes(ty, a) == ctypes_change_attributes((b : Ctypes_attr) => ctypes_attr_union(a, b), ty)",
  )
  def(
    "ctypes_bitsize_intsize",
    (
      #|ctypes_bitsize_intsize(Ctypes_I8) == int_of_num(8) &&
      #|ctypes_bitsize_intsize(Ctypes_I16) == int_of_num(16) &&
      #|ctypes_bitsize_intsize(Ctypes_I32) == int_of_num(32) &&
      #|ctypes_bitsize_intsize(Ctypes_IBool) == int_of_num(1)
    ),
  )
  datatype("ctypes_struct_or_union", "enum Ctypes_struct_or_union { Ctypes_Struct; Ctypes_Union }")
  datatype(
    "ctypes_member",
    (
      #|enum Ctypes_member {
      #|  Ctypes_Member_plain(Positive, Ctypes_type);
      #|  Ctypes_Member_bitfield(Positive, Ctypes_intsize, Ctypes_signedness, Ctypes_attr, Int, Bool)
      #|}
    ),
  )
  type_alias("ctypes_members", "List[Ctypes_member]")
  datatype(
    "ctypes_composite_definition",
    "enum Ctypes_composite_definition { Ctypes_Composite(Positive, Ctypes_struct_or_union, Ctypes_members, Ctypes_attr) }",
  )
  def(
    "ctypes_name_member",
    (
      #|ctypes_name_member(Ctypes_Member_plain(id, t)) == id &&
      #|ctypes_name_member(Ctypes_Member_bitfield(id, sz, sg, a, w, p)) == id
    ),
  )
  def(
    "ctypes_type_member",
    (
      #|ctypes_type_member(Ctypes_Member_plain(id, t)) == t &&
      #|ctypes_type_member(Ctypes_Member_bitfield(id, sz, sg, a, w, p)) ==
      #|  Ctypes_Tint(sz, (if w < ctypes_bitsize_intsize(sz) { Ctypes_Signed } else { sg }), a)
    ),
  )
  def(
    "ctypes_member_is_padding",
    (
      #|ctypes_member_is_padding(Ctypes_Member_plain(id, t)) == F &&
      #|ctypes_member_is_padding(Ctypes_Member_bitfield(id, sz, sg, a, w, p)) == p
    ),
  )
  def("ctypes_name_composite_def", "ctypes_name_composite_def(Ctypes_Composite(id, su, m, a)) == id")
}

///|
fn define_ctypes_composite() -> Unit raise {
  let rep = "(Ctypes_struct_or_union, Ctypes_members, Ctypes_attr, Int, Int, Num)"
  let fields = "∀ su : Ctypes_struct_or_union, ∀ ms : Ctypes_members, ∀ a : Ctypes_attr, ∀ sz : Int, ∀ al : Int, ∀ r : Num"
  let r = "ctypes_dest_composite(c)"
  let pairs = [@pair.thm("FST"), @pair.thm("SND")]
  def(
    "ctypes_composite_wf",
    (
      #|∀ sz : Int, ∀ al : Int, ctypes_composite_wf(sz, al) ==
      #|  (sz >= int_of_num(0) && (∃ n : Num, al == two_power_nat(n)) && divides(al, sz))
    ),
  )
  let exists = @decl.prove(
    tm("∃ d : \{rep}, ctypes_composite_wf(FST(SND(SND(SND(d)))), FST(SND(SND(SND(SND(d))))))"),
    seq([
      @tactics.exists_tac(tm("(Ctypes_Struct, (NIL : Ctypes_members), ctypes_noattr, int_of_num(0), int_of_num(1), 0)")),
      rw([thm("ctypes_composite_wf"), thm("two_power_nat"), @int.thm("int_divides")] + pairs),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(@list.List([
        @int.int_arith_tac,
        seq([@tactics.exists_tac(tm("0")), @tactics.conv_tac(@calc_num.num_reduce_conv), rw([])]),
        seq([@tactics.exists_tac(tm("int_of_num(0)")), @int.int_arith_tac]),
      ])),
    ]),
  )
  let tybij = @class.new_type_definition("ctypes_composite", ("ctypes_abs_composite", "ctypes_dest_composite"), exists)
  record("ctypes_composite_tybij", tybij, "datatype")
  def("ctypes_mk_composite", "\{fields}, Ctypes_Build_composite(su, ms, a, sz, al, r) == ctypes_abs_composite((su, ms, a, sz, al, r))")
  def("ctypes_co_su", "∀ c : Ctypes_composite, ctypes_co_su(c) == FST(\{r})")
  def("ctypes_co_members", "∀ c : Ctypes_composite, ctypes_co_members(c) == FST(SND(\{r}))")
  def("ctypes_co_attr", "∀ c : Ctypes_composite, ctypes_co_attr(c) == FST(SND(SND(\{r})))")
  def("ctypes_co_sizeof", "∀ c : Ctypes_composite, ctypes_co_sizeof(c) == FST(SND(SND(SND(\{r}))))")
  def("ctypes_co_alignof", "∀ c : Ctypes_composite, ctypes_co_alignof(c) == FST(SND(SND(SND(SND(\{r})))))")
  def("ctypes_co_rank", "∀ c : Ctypes_composite, ctypes_co_rank(c) == SND(SND(SND(SND(SND(\{r})))))")
  let projections = ["su", "members", "attr", "sizeof", "alignof", "rank"].map(s => thm("ctypes_co_" + s))
  let rep_id = @equal.gsym(@bool.conjunct2(tybij))
  let c = "Ctypes_Build_composite(su, ms, a, sz, al, r)"
  lemma(
    "ctypes_mk_composite_fields",
    (
      $|\{fields}, ctypes_composite_wf(sz, al) →
      $|  ctypes_co_su(\{c}) == su && ctypes_co_members(\{c}) == ms &&
      $|  ctypes_co_attr(\{c}) == a && ctypes_co_sizeof(\{c}) == sz &&
      $|  ctypes_co_alignof(\{c}) == al && ctypes_co_rank(\{c}) == r
    ),
    seq([
      strip(),
      have(
        "ctypes_dest_composite(ctypes_abs_composite(((su : Ctypes_struct_or_union), (ms : Ctypes_members), (a : Ctypes_attr), (sz : Int), (al : Int), (r : Num)))) == (su, ms, a, sz, al, r)",
        asm_rw([rep_id] + pairs),
      ),
      asm_rw(projections + [thm("ctypes_mk_composite")] + pairs),
    ]),
  )
  let wf_tac = seq([rw(projections), meson([tybij])])
  lemma("ctypes_co_sizeof_pos", "∀ c : Ctypes_composite, ctypes_co_sizeof(c) >= int_of_num(0)", seq([
    have("∀ c : Ctypes_composite, ctypes_composite_wf(ctypes_co_sizeof(c), ctypes_co_alignof(c))", wf_tac),
    meson([thm("ctypes_composite_wf")]),
  ]))
  lemma("ctypes_co_alignof_two_p", "∀ c : Ctypes_composite, ∃ n : Num, ctypes_co_alignof(c) == two_power_nat(n)", seq([
    have("∀ c : Ctypes_composite, ctypes_composite_wf(ctypes_co_sizeof(c), ctypes_co_alignof(c))", wf_tac),
    meson([thm("ctypes_composite_wf")]),
  ]))
  lemma("ctypes_co_sizeof_alignof", "∀ c : Ctypes_composite, divides(ctypes_co_alignof(c), ctypes_co_sizeof(c))", seq([
    have("∀ c : Ctypes_composite, ctypes_composite_wf(ctypes_co_sizeof(c), ctypes_co_alignof(c))", wf_tac),
    meson([thm("ctypes_composite_wf")]),
  ]))
  type_alias("ctypes_composite_env", "Ptree_tree[Ctypes_composite]")
  datatype(
    "ctypes_bitfield",
    "enum Ctypes_bitfield { Ctypes_Full; Ctypes_Bits(Ctypes_intsize, Ctypes_signedness, Int, Int) }",
  )
}

///|
fn define_ctypes_type_operations() -> Unit raise {
  def("ctypes_type_int32s", "ctypes_type_int32s == Ctypes_Tint(Ctypes_I32, Ctypes_Signed, ctypes_noattr)")
  def("ctypes_type_bool", "ctypes_type_bool == Ctypes_Tint(Ctypes_IBool, Ctypes_Signed, ctypes_noattr)")
  def(
    "ctypes_typeconv",
    (
      #|∀ t : Ctypes_type, ctypes_typeconv(t) == match t {
      #|  Ctypes_Tint(Ctypes_I8, sg, a) => ctypes_type_int32s;
      #|  Ctypes_Tint(Ctypes_I16, sg, a) => ctypes_type_int32s;
      #|  Ctypes_Tint(Ctypes_IBool, sg, a) => ctypes_type_int32s;
      #|  Ctypes_Tarray(elt, n, a) => Ctypes_Tpointer(elt, ctypes_noattr);
      #|  Ctypes_Tfunction(args, res, cc) => Ctypes_Tpointer(t, ctypes_noattr);
      #|  other => ctypes_remove_attributes(other)
      #|}
    ),
  )
  def(
    "ctypes_default_argument_conversion",
    (
      #|∀ t : Ctypes_type, ctypes_default_argument_conversion(t) == match t {
      #|  Ctypes_Tfloat(fs, a) => Ctypes_Tfloat(Ctypes_F64, ctypes_noattr);
      #|  other => ctypes_typeconv(other)
      #|}
    ),
  )
  let env = "(env : Ctypes_composite_env)"
  rec_def(
    "ctypes_complete_type", thm("ctypes_type_recursion"),
    (
      $|ctypes_complete_type(\{env}, Ctypes_Tvoid) == F &&
      $|ctypes_complete_type(env, Ctypes_Tint(sz, sg, a)) == T &&
      $|ctypes_complete_type(env, Ctypes_Tlong(sg, a)) == T &&
      $|ctypes_complete_type(env, Ctypes_Tfloat(fs, a)) == T &&
      $|ctypes_complete_type(env, Ctypes_Tpointer(t, a)) == T &&
      $|ctypes_complete_type(env, Ctypes_Tarray(t, n, a)) == ctypes_complete_type(env, t) &&
      $|ctypes_complete_type(env, Ctypes_Tfunction(args, res, cc)) == F &&
      $|ctypes_complete_type(env, Ctypes_Tstruct(id, a)) == (match ptree_get(id, env) { SOME(co) => T; NONE => F }) &&
      $|ctypes_complete_type(env, Ctypes_Tunion(id, a)) == (match ptree_get(id, env) { SOME(co) => T; NONE => F })
    ),
  )
  def(
    "ctypes_complete_or_function_type",
    (
      #|∀ env : Ctypes_composite_env, ∀ t : Ctypes_type,
      #|ctypes_complete_or_function_type(env, t) == match t {
      #|  Ctypes_Tfunction(args, res, cc) => T;
      #|  other => ctypes_complete_type(env, other)
      #|}
    ),
  )
  def(
    "ctypes_align_attr",
    (
      #|∀ a : Ctypes_attr, ∀ al : Int,
      #|ctypes_align_attr(a, al) == match ctypes_attr_alignas(a) {
      #|  SOME(n) => two_p(int_of_num(n));
      #|  NONE => al
      #|}
    ),
  )
  let int_size =
    #|match sz {
    #|  Ctypes_I8 => int_of_num(1);
    #|  Ctypes_I16 => int_of_num(2);
    #|  Ctypes_I32 => int_of_num(4);
    #|  Ctypes_IBool => int_of_num(1)
    #|}
  let ptr_size = "if archi_ptr64 { int_of_num(8) } else { int_of_num(4) }"
  let get_align =
    "match ptree_get(id, env) { SOME(co) => ctypes_co_alignof(co); NONE => int_of_num(1) }"
  let get_size =
    "match ptree_get(id, env) { SOME(co) => ctypes_co_sizeof(co); NONE => int_of_num(0) }"
  rec_def(
    "ctypes_alignof", thm("ctypes_type_recursion"),
    (
      $|ctypes_alignof(\{env}, Ctypes_Tvoid) == ctypes_align_attr(ctypes_noattr, int_of_num(1)) &&
      $|ctypes_alignof(env, Ctypes_Tint(sz, sg, a)) == ctypes_align_attr(a, \{int_size}) &&
      $|ctypes_alignof(env, Ctypes_Tlong(sg, a)) == ctypes_align_attr(a, archi_align_int64) &&
      $|ctypes_alignof(env, Ctypes_Tfloat(fs, a)) == ctypes_align_attr(a,
      $|  match fs { Ctypes_F32 => int_of_num(4); Ctypes_F64 => archi_align_float64 }) &&
      $|ctypes_alignof(env, Ctypes_Tpointer(t, a)) == ctypes_align_attr(a, \{ptr_size}) &&
      $|ctypes_alignof(env, Ctypes_Tarray(t, n, a)) == ctypes_align_attr(a, ctypes_alignof(env, t)) &&
      $|ctypes_alignof(env, Ctypes_Tfunction(args, res, cc)) == ctypes_align_attr(ctypes_noattr, int_of_num(1)) &&
      $|ctypes_alignof(env, Ctypes_Tstruct(id, a)) == ctypes_align_attr(a, \{get_align}) &&
      $|ctypes_alignof(env, Ctypes_Tunion(id, a)) == ctypes_align_attr(a, \{get_align})
    ),
  )
  rec_def(
    "ctypes_sizeof", thm("ctypes_type_recursion"),
    (
      $|ctypes_sizeof(\{env}, Ctypes_Tvoid) == int_of_num(1) &&
      $|ctypes_sizeof(env, Ctypes_Tint(sz, sg, a)) == (\{int_size}) &&
      $|ctypes_sizeof(env, Ctypes_Tlong(sg, a)) == int_of_num(8) &&
      $|ctypes_sizeof(env, Ctypes_Tfloat(fs, a)) == (match fs { Ctypes_F32 => int_of_num(4); Ctypes_F64 => int_of_num(8) }) &&
      $|ctypes_sizeof(env, Ctypes_Tpointer(t, a)) == (\{ptr_size}) &&
      $|ctypes_sizeof(env, Ctypes_Tarray(t, n, a)) == ctypes_sizeof(env, t) * max(int_of_num(0), n) &&
      $|ctypes_sizeof(env, Ctypes_Tfunction(args, res, cc)) == int_of_num(1) &&
      $|ctypes_sizeof(env, Ctypes_Tstruct(id, a)) == (\{get_size}) &&
      $|ctypes_sizeof(env, Ctypes_Tunion(id, a)) == (\{get_size})
    ),
  )
  rec_def(
    "ctypes_naturally_aligned", thm("ctypes_type_recursion"),
    (
      #|ctypes_naturally_aligned(Ctypes_Tvoid) == (ctypes_attr_alignas(ctypes_noattr) == NONE) &&
      #|ctypes_naturally_aligned(Ctypes_Tint(sz, sg, a)) == (ctypes_attr_alignas(a) == NONE) &&
      #|ctypes_naturally_aligned(Ctypes_Tlong(sg, a)) == (ctypes_attr_alignas(a) == NONE) &&
      #|ctypes_naturally_aligned(Ctypes_Tfloat(fs, a)) == (ctypes_attr_alignas(a) == NONE) &&
      #|ctypes_naturally_aligned(Ctypes_Tpointer(t, a)) == (ctypes_attr_alignas(a) == NONE) &&
      #|ctypes_naturally_aligned(Ctypes_Tarray(t, n, a)) == (ctypes_attr_alignas(a) == NONE && ctypes_naturally_aligned(t)) &&
      #|ctypes_naturally_aligned(Ctypes_Tfunction(args, res, cc)) == (ctypes_attr_alignas(ctypes_noattr) == NONE) &&
      #|ctypes_naturally_aligned(Ctypes_Tstruct(id, a)) == (ctypes_attr_alignas(a) == NONE) &&
      #|ctypes_naturally_aligned(Ctypes_Tunion(id, a)) == (ctypes_attr_alignas(a) == NONE)
    ),
  )
}

///|
fn define_ctypes_layout() -> Unit raise {
  def("ctypes_bitalignof", "∀ env : Ctypes_composite_env, ∀ t : Ctypes_type, ctypes_bitalignof(env, t) == ctypes_alignof(env, t) * int_of_num(8)")
  def("ctypes_bitsizeof", "∀ env : Ctypes_composite_env, ∀ t : Ctypes_type, ctypes_bitsizeof(env, t) == ctypes_sizeof(env, t) * int_of_num(8)")
  def(
    "ctypes_bitalignof_intsize",
    (
      #|ctypes_bitalignof_intsize(Ctypes_I8) == int_of_num(8) &&
      #|ctypes_bitalignof_intsize(Ctypes_I16) == int_of_num(16) &&
      #|ctypes_bitalignof_intsize(Ctypes_I32) == int_of_num(32) &&
      #|ctypes_bitalignof_intsize(Ctypes_IBool) == int_of_num(8)
    ),
  )
  def(
    "ctypes_next_field",
    (
      #|ctypes_next_field((env : Ctypes_composite_env), (pos : Int), Ctypes_Member_plain(id, t)) ==
      #|  align(pos, ctypes_bitalignof(env, t)) + ctypes_bitsizeof(env, t) &&
      #|ctypes_next_field(env, pos, Ctypes_Member_bitfield(id, sz, sg, a, w, p)) ==
      #|  ((s : Int) => if w <= int_of_num(0) { align(pos, s) } else {
      #|    ((next : Int) => if pos + w <= next { pos + w } else { next + w })(floor(pos, s) + s)
      #|  })(ctypes_bitalignof_intsize(sz))
    ),
  )
  def(
    "ctypes_layout_field",
    (
      $|ctypes_layout_field((env : Ctypes_composite_env), (pos : Int), Ctypes_Member_plain(id, t)) ==
      $|  OK((zdiv(align(pos, ctypes_bitalignof(env, t)), int_of_num(8)), Ctypes_Full)) &&
      $|ctypes_layout_field(env, pos, Ctypes_Member_bitfield(id, sz, sg, a, w, p)) ==
      $|  (if w <= int_of_num(0) { Error(msg(\{@lib.coq_string("accessing zero-width bitfield")})) }
      $|   else { if ctypes_bitsize_intsize(sz) < w { Error(msg(\{@lib.coq_string("bitfield too wide")})) }
      $|   else {
      $|     ((s : Int) => ((start : Int) => ((next : Int) =>
      $|       if pos + w <= next { OK((zdiv(start, int_of_num(8)), Ctypes_Bits(sz, sg, pos - start, w))) }
      $|       else { OK((zdiv(next, int_of_num(8)), Ctypes_Bits(sz, sg, int_of_num(0), w))) }
      $|     )(start + s))(floor(pos, s)))(ctypes_bitalignof_intsize(sz))
      $|   } })
    ),
  )
  def(
    "ctypes_layout_start",
    (
      #|ctypes_layout_start((p : Int), Ctypes_Full) == p * int_of_num(8) &&
      #|ctypes_layout_start(p, Ctypes_Bits(sz, sg, pos, w)) == p * int_of_num(8) + pos
    ),
  )
  def(
    "ctypes_layout_width",
    (
      #|ctypes_layout_width((env : Ctypes_composite_env), (t : Ctypes_type), Ctypes_Full) == ctypes_bitsizeof(env, t) &&
      #|ctypes_layout_width(env, t, Ctypes_Bits(sz, sg, pos, w)) == w
    ),
  )
  def(
    "ctypes_layout_alignment",
    (
      #|ctypes_layout_alignment((env : Ctypes_composite_env), (t : Ctypes_type), Ctypes_Full) == ctypes_alignof(env, t) &&
      #|ctypes_layout_alignment(env, t, Ctypes_Bits(sz, sg, pos, w)) == zdiv(ctypes_bitalignof_intsize(sz), int_of_num(8))
    ),
  )
  rec_def(
    "ctypes_alignof_composite", @ind_types.thm("list_RECURSION"),
    (
      #|ctypes_alignof_composite((env : Ctypes_composite_env), (NIL : Ctypes_members)) == int_of_num(1) &&
      #|ctypes_alignof_composite(env, CONS(m, ms)) ==
      #|  (if ctypes_member_is_padding(m) { ctypes_alignof_composite(env, ms) }
      #|   else { max(ctypes_alignof(env, ctypes_type_member(m)), ctypes_alignof_composite(env, ms)) })
    ),
  )
  rec_def(
    "ctypes_bitsizeof_struct", @ind_types.thm("list_RECURSION"),
    (
      #|ctypes_bitsizeof_struct((env : Ctypes_composite_env), (cur : Int), (NIL : Ctypes_members)) == cur &&
      #|ctypes_bitsizeof_struct(env, cur, CONS(m, ms)) == ctypes_bitsizeof_struct(env, ctypes_next_field(env, cur, m), ms)
    ),
  )
  def("ctypes_bytes_of_bits", "∀ n : Int, ctypes_bytes_of_bits(n) == zdiv(n + int_of_num(7), int_of_num(8))")
  def(
    "ctypes_sizeof_struct",
    "∀ env : Ctypes_composite_env, ∀ ms : Ctypes_members, ctypes_sizeof_struct(env, ms) == ctypes_bytes_of_bits(ctypes_bitsizeof_struct(env, int_of_num(0), ms))",
  )
  rec_def(
    "ctypes_sizeof_union", @ind_types.thm("list_RECURSION"),
    (
      #|ctypes_sizeof_union((env : Ctypes_composite_env), (NIL : Ctypes_members)) == int_of_num(0) &&
      #|ctypes_sizeof_union(env, CONS(m, ms)) == max(ctypes_sizeof(env, ctypes_type_member(m)), ctypes_sizeof_union(env, ms))
    ),
  )
}

// Evaluate Ctypes layout and program construction in the HOL kernel.
// The char/int struct is also used for Cop pointer arithmetic.

///|
fn cfrontend_eval(rules : Array[@kernel.Thm]) -> @equal.Conv raise {
  let rewrite = @decl.rewrite_conv(@list.List(rules))
  @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(rewrite),
    @ind_types.match_conv,
    @equal.beta_conv,
    @equal.changed_conv(@int.int_reduce_conv),
    @equal.changed_conv(@calc_num.num_reduce_conv),
    @equal.changed_conv(@words.word_reduce_conv),
  ])))
}

///|
fn cfrontend_assert_eval(eval : @equal.Conv, call : String, expected : String) -> Unit raise {
  let tm = @common.tm
  let result = eval(tm(call))
  let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(result))
  let (_, want) = @kernel.dest_eq(@kernel.concl(eval(tm(expected))))
  assert_true(@basics.aconv(lhs, tm(call)))
  if !@basics.aconv(rhs, want) {
    raise Failure(call + " computed " + @common.show(rhs) + ", expected " + @common.show(want))
  }
  assert_true(@kernel.hyp(result).is_empty())
}

///|
struct CtypesStructFixture {
  members : String
  types : String
  ty : String
  env : String
  rules : Array[@kernel.Thm]
}

///|
fn ctypes_struct_fixture() -> CtypesStructFixture raise {
  let th = @cfrontend.thm
  let tm = @common.tm
  let rules = [
    "ctypes_build_composite_env", "ctypes_add_composite_definitions",
    "ctypes_composite_of_def", "ctypes_complete_members", "ctypes_complete_type",
    "ctypes_alignof_composite", "ctypes_sizeof_composite", "ctypes_sizeof_struct",
    "ctypes_bitsizeof_struct", "ctypes_bytes_of_bits", "ctypes_rank_members",
    "ctypes_rank_type", "ctypes_next_field", "ctypes_bitalignof", "ctypes_bitsizeof",
    "ctypes_sizeof", "ctypes_alignof", "ctypes_align_attr",
    "ctypes_attr_alignas", "ctypes_noattr", "ctypes_member_is_padding",
    "ctypes_type_member", "ctypes_name_member", "ctypes_field_offset",
    "ctypes_field_offset_rec", "ctypes_layout_field", "ctypes_make_program",
    "align", "zdiv", "ptree_get", "ptree_set", "ptree_set0", "ptree_empty",
    "ptree_get'", "bind",
  ].map(th) + [
    @ind_types.distinctness("positive"),
    @arith.thm("MAX"),
  ]
  // Positive keys for s, c and x.
  let attr = "ctypes_noattr"
  let members =
    "[Ctypes_Member_plain(XO(XH), Ctypes_Tint(Ctypes_I8, Ctypes_Signed, \{attr})), Ctypes_Member_plain(XI(XH), Ctypes_Tint(Ctypes_I32, Ctypes_Signed, \{attr}))]"
  let types = "[Ctypes_Composite(XH, Ctypes_Struct, \{members}, \{attr})]"
  let ty = "Ctypes_Tstruct(XH, \{attr})"
  let empty = "(ptree_empty : Ctypes_composite_env)"
  let co = "Ctypes_Build_composite(Ctypes_Struct, \{members}, \{attr}, int_of_num(8), int_of_num(4), 0)"
  let env = "ptree_set(XH, \{co}, \{empty})"
  // Discharge the subtype predicate using the composite construction
  // theorem, then reduce the projections for the concrete record.
  let fields = @equal.conv_rule(
    cfrontend_eval(rules),
    @bool.specl(
      @list.List([tm(empty), tm("Ctypes_Struct"), tm(members), tm(attr)]),
      th("ctypes_composite_of_def_fields"),
    ),
  )
  let rules = [@bool.conjunct1(fields), @bool.conjunct2(fields)] + rules
  { members, types, ty, env, rules }
}

///|
test "Ctypes lays out a char followed by an int and builds a program" {
  @cfrontend.load()
  let { members, types, ty, env, rules } = ctypes_struct_fixture()
  let eval = cfrontend_eval(rules)
  let defs = "(NIL : List[(Positive, Globdef[Ctypes_fundef[Num], Ctypes_type])])"
  for (call, expected) in [
    ("ctypes_build_composite_env(\{types})", "OK(\{env})"),
    ("ctypes_sizeof(\{env}, \{ty})", "int_of_num(8)"),
    ("ctypes_alignof(\{env}, \{ty})", "int_of_num(4)"),
    ("ctypes_field_offset(\{env}, XI(XH), \{members})", "OK((int_of_num(4), Ctypes_Full))"),
    ("ctypes_make_program(\{types}, \{defs}, NIL, XH)", "OK(Ctypes_Build_program(\{defs}, NIL, XH, \{types}, \{env}))"),
  ] {
    cfrontend_assert_eval(eval, call, expected)
  }
}

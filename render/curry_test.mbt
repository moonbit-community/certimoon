///|
fn nary_bool(name : String, arity : Int32) -> @kernel.Term raise {
  ignore(@bool.thm("TRUTH"))
  let b = @kernel.bool_ty
  let arrow = (a, c) => @kernel.mk_type("fun", List([a, c]))
  if !@kernel.constants().iter().any(c => c.0 == name) {
    let mut ty = b
    for _ in 0..<arity {
      ty = arrow(b, ty)
    }
    @kernel.new_constant(name, ty)
  }
  @kernel.mk_const(name, List([]))
}

///|
test "curry rules split applications by group and leave shorter calls alone" {
  let c = nary_bool("render_st", 5)
  let curry = @render.Curry::new(c, groups=[2, 3])
  let full = @term_syntax.parse_term(
    "∀ a : Bool, ∀ b : Bool, ∀ x : Bool, ∀ y : Bool, ∀ z : Bool, render_st(a, b, x, y, z)",
  )
  let shown = @render.statement(full, curries=[curry])
  inspect(
    shown.text,
    content="∀ (a b x y z : Bool), render_st(a, b)(x, y, z)",
  )
  assert_eq(shown.canonical, @render.layout_statement(full))
  assert_eq(shown.references.length(), 1)
  assert_eq(shown.references[0].constant, "render_st")
  let cs = shown.text.to_array()
  let r = shown.references[0]
  assert_eq(
    String::from_array(cs[r.start:r.start + r.length].to_owned()),
    "render_st",
  )
  // Fewer or equal to groups[0] arguments: untouched
  let partial = @term_syntax.parse_term(
    "∀ a : Bool, ∀ b : Bool, render_st(a, b) == render_st(b, a)",
  )
  assert_eq(
    @render.layout_statement(partial, curries=[curry]),
    @render.layout_statement(partial),
  )
  // Intermediate arity: splits remaining args into the second group
  let mid = @term_syntax.parse_term(
    "∀ a : Bool, ∀ b : Bool, ∀ x : Bool, render_st(a, b, x) == render_st(b, a, x)",
  )
  inspect(
    @render.layout_statement(mid, curries=[curry]),
    content="∀ (a b x : Bool), render_st(a, b)(x) == render_st(b, a)(x)",
  )
  // Shadowed bound variable is unaffected
  let shadowed = @term_syntax.parse_term(
    "∀ render_st : (Bool, Bool, Bool, Bool, Bool) -> Bool, render_st(true, false, true, false, true)",
  )
  assert_eq(
    @render.layout_statement(shadowed, curries=[curry]),
    @render.layout_statement(shadowed),
  )
}

///|
test "curry rules compose with infix and atomic rules" {
  let c = nary_bool("render_st_mix", 4)
  let curry = @render.Curry::new(c, groups=[2, 2])
  let infix = rule("render_st_join")
  let atom = sample_atom(text="0x")
  let t = @term_syntax.parse_term(
    "∀ a : Bool, ∀ b : Bool, ∀ c : Bool, render_st_mix(render_st_join(a, b), render_atom_build(true, false), b, c)",
  )
  inspect(
    @render.layout_statement(
      t,
      infixes=[infix],
      atoms=[atom],
      curries=[curry],
    ),
    content="∀ (a b c : Bool), render_st_mix(a * b, 0x)(b, c)",
  )
}

///|
test "bind_frees hoists free definition parameters and composes with curry" {
  let c = nary_bool("render_st_def", 5)
  let curry = @render.Curry::new(c, groups=[2, 3])
  let eq = @term_syntax.parse_term(
    "render_st_def((v : Bool), (l : Bool), (vs : Bool), (lc : Bool), (h : Bool)) == (vs == v && lc == l && h)",
  )
  let shown = @render.statement(eq, curries=[curry], bind_frees=true)
  inspect(
    shown.text,
    content=(
      #|∀ (v l vs lc h : Bool),
      #|  render_st_def(v, l)(vs, lc, h) == (vs == v && lc == l && h)
    ),
  )
  assert_eq(shown.canonical, @render.layout_statement(eq))
  assert_true(shown.text != shown.canonical)
  // Multi-equation definition with free variables
  let multi = @term_syntax.parse_term(
    "render_st_def(true, (l : Bool), (vs : Bool), (lc : Bool), (h : Bool)) == l && render_st_def(false, l, vs, lc, h) == h",
  )
  inspect(
    @render.layout_statement(multi, curries=[curry], bind_frees=true),
    content=(
      #|∀ (l vs lc h : Bool),
      #|  render_st_def(true, l)(vs, lc, h) == l
      #|  && render_st_def(false, l)(vs, lc, h) == h
    ),
  )
}

///|
test "curry configuration rejects invalid constants and group sizes" {
  let c = nary_bool("render_st_bad", 3)
  let variable = @kernel.mk_var("p", @kernel.bool_ty)
  try @render.Curry::new(variable, groups=[1, 1]) catch {
    _ => ()
  } noraise {
    _ => fail("accepted non-constant")
  }
  for bad in [[], [0, 1], [-1, 1], [3], [2, 2]] {
    try @render.Curry::new(c, groups=bad) catch {
      _ => ()
    } noraise {
      _ => fail("accepted invalid groups")
    }
  }
}

///|
test "export_entry records doc and canonical_statement without references" {
  let json = @render.export_entry(
    "definition",
    "st",
    "∀ (v : Bool), st(v) == v",
    ["st"],
    ["st"],
    "logic/state.mbt:1:1",
    canonical="st((v : Bool)) == v",
    doc="Exact state predicate.",
  ).stringify()
  assert_true(json.contains("\"doc\":\"Exact state predicate.\""))
  assert_true(json.contains("\"canonical_statement\":\"st((v : Bool)) == v\""))
  let plain = @render.export_entry(
    "definition",
    "st",
    "st == true",
    ["st"],
    ["st"],
    "logic/state.mbt:1:1",
    canonical="st == true",
    doc="",
  ).stringify()
  assert_false(plain.contains("\"doc\""))
  assert_false(plain.contains("\"canonical_statement\""))
  let md = @render.render_listing(
    "Title",
    "Intro",
    [("definition", "st", "st == true")],
    docs=["Exact state."],
  )
  assert_true(md.contains("definition `st`\n\nExact state.\n\n```\nst == true\n```"))
}

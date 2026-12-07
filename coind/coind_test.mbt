///|
test "the examples are theorems, with no new axioms" {
  @coind.load()
  @testkit.check_axioms()
  for name in @coind.names() {
    assert_true(@kernel.hyp(@coind.thm(name)).is_empty(), msg=name)
  }
}

///|
/// The theory as a document: __snapshot__/theory.md.
test "the theory listing" (t : @test.Test) {
  t.write(@coind.listing())
  t.snapshot(filename="theory.md")
}

///|
fn coind_def(s : String) -> (@kernel.Thm, @kernel.Thm, @kernel.Thm) raise {
  @coind.new_coinductive_definition(@coind.tm(s))
}

///|
fn show(th : @kernel.Thm) -> String raise {
  @term_syntax.print_term(@kernel.concl(th))
}

///|
test "a conclusion that is not a variable is an equation in the cases; the gfp is the right one" {
  let (_, _, cases) = coind_def(
    "∀ n : Num, (INFD : (Num) -> Bool)(n) → INFD(SUC(n))",
  )
  inspect(
    show(cases),
    content="∀ a0 : Num, INFD(a0) == (∃ n : Num, a0 == SUC(n) && INFD(n))",
  )
  // no number has an infinite descent, so the relation is empty: by
  // induction, from the cases
  let empty = @tactics.prove(
    @coind.tm("∀ n : Num, !INFD(n)"),
    @tactics.every(@list.List([
      @nums.induct_tac,
      @simp.once_rewrite_tac(@list.List([cases])),
      @meson.asm_meson_tac(@list.List([@nums.thm("NOT_SUC"), @nums.thm("SUC_INJ")])),
    ])),
  )
  assert_true(@kernel.hyp(empty).is_empty())
  @testkit.check_axioms()
}

///|
test "rules with no hypothesis, and a variable repeated in a conclusion" {
  let (_, _, top) = coind_def("∀ x : A, (TOP : (A) -> Bool)(x)")
  inspect(show(top), content="∀ a0 : A, TOP(a0) == true")
  let (rules, _, diag) = coind_def("∀ x : A, (DIAG : (A, A) -> Bool)(x, x)")
  inspect(show(rules), content="∀ x : A, DIAG(x, x)")
  inspect(show(diag), content="∀ a0 : A, ∀ a1 : A, DIAG(a0, a1) == (a1 == a0)")
}

///|
test "a hypothesis under a quantifier, with a parameter" {
  let (rules, coinduct, _) = coind_def(
    "∀ x : A, (∀ y : A, (R : (A, A) -> Bool)(x, y) → (SAFE : ((A, A) -> Bool, A) -> Bool)(R, y)) → SAFE(R, x)",
  )
  inspect(
    show(rules),
    content="∀ R : (A, A) -> Bool, ∀ x : A, (∀ y : A, R(x, y) → SAFE(R, y)) → SAFE(R, x)",
  )
  // every state is safe: coinduction with every state
  let all = @tactics.prove(
    @coind.tm("∀ R : (A, A) -> Bool, ∀ x : A, SAFE(R, x)"),
    @tactics.every(@list.List([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([@coind.tm("(R : (A, A) -> Bool)"), @coind.tm("(y : A) => true")]),
          coinduct,
        ),
      ),
      @tactics.beta_tac,
      @meson.asm_meson_tac(@list.List([])),
    ])),
  )
  assert_true(@kernel.hyp(all).is_empty())
  @testkit.check_axioms()
}

///|
test "the same rules again give the same theorems" {
  let rules = "∀ x : A, (TWICE : (A) -> Bool)(x) → TWICE(x)"
  let (r1, c1, k1) = coind_def(rules)
  let n = @kernel.constants().length()
  let (r2, c2, k2) = coind_def(rules)
  assert_eq(@kernel.constants().length(), n)
  assert_eq(show(r1), show(r2))
  assert_eq(show(c1), show(c2))
  assert_eq(show(k1), show(k2))
}

///|
test "rules that are not monotone, or use parameters inconsistently, are refused" {
  let neg = try Ok(coind_def("∀ x : A, !(NEG : (A) -> Bool)(x) → NEG(x)")) catch {
    e => Err(e)
  }
  guard neg is Err(Failure(msg)) else { fail("NEG was defined") }
  assert_true(msg.contains("not monotone"), msg~)
  let inconsistent = try
    Ok(
      coind_def(
        "(∀ x : A, (F2 : ((A, A) -> Bool, A) -> Bool)((R : (A, A) -> Bool), x)) && (∀ x : A, F2((Q : (A, A) -> Bool), x))",
      ),
    )
  catch {
    e => Err(e)
  }
  guard inconsistent is Err(Failure(msg)) else { fail("F2 was defined") }
  assert_true(msg.contains("schematic"), msg~)
}

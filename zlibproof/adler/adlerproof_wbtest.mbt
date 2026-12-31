///|
test "the theory listing" (t : @test.Test) {
  t.write(listing())
  t.snapshot(filename="theory.md")
}

///|
test "the theory as data" (t : @test.Test) {
  t.write(listing_json())
  t.snapshot(filename="theory.json")
}

///|
test "what each theorem depends on" (t : @test.Test) {
  t.write(dependencies())
  t.snapshot(filename="dependencies.md")
}

///|
test "shared SIMD Adler-32 update proof is closed and axiom-free" {
  let (_, _, safe, term) = update_proof()
  assert_true(@kernel.hyp(safe).is_empty())
  assert_eq(@kernel.hyp(term).length(), 1)
  let body = thm("adler_update_body")
  assert_true(@kernel.hyp(body).is_empty())
  assert_true(@kernel.frees(@kernel.concl(body)).is_empty())
  @testkit.check_axioms()
}

///|
test "typed Adler predicates agree with the public string API" {
  let (pre, post, _, _) = update_proof()
  let (typed_pre, typed_post) = update_predicates()
  assert_true(@basics.aconv(adler_mem_term(state_vars()), @logic.tm(adler_mem)))
  assert_true(@basics.aconv(adler_limits_term(), @logic.tm(adler_limits)))
  assert_true(@basics.aconv(typed_pre, @logic.tm(pre)))
  assert_true(@basics.aconv(typed_post, @logic.tm(post)))
}

///|
test "inline Adler program and total contract match the independent roots" {
  load()
  for name, expected in release_roots() {
    let root = thm(name)
    assert_true(@kernel.hyp(root).is_empty())
    assert_true(@kernel.frees(@kernel.concl(root)).is_empty())
    assert_true(@basics.aconv(@kernel.concl(root), expected))
  }
  @testkit.check_axioms()
}

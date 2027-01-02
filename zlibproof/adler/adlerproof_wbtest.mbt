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
test "inline Adler program and total contract match the independent roots" {
  load()
  let roots = release_roots()
  assert_eq(roots.length(), 4)
  for name, expected in roots {
    let root = thm(name)
    assert_true(@kernel.hyp(root).is_empty())
    assert_true(@kernel.frees(@kernel.concl(root)).is_empty())
    assert_true(@basics.aconv(@kernel.concl(root), expected))
  }
  @testkit.check_axioms()
}

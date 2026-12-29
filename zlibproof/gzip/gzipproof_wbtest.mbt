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
test "release closure and independently stated roots" {
  load()
  check_closure()
  let roots = release_roots()
  assert_eq(roots.length(),2)
  for name,want in roots {
    let actual = thm(name)
    assert_true(@kernel.hyp(actual).is_empty())
    assert_true(@basics.aconv(@kernel.concl(actual),want))
  }
  @testkit.check_axioms()
}

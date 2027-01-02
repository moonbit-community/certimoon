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
test "shared proof rules" (t : @test.Test) {
  t.write(shared().listing())
  t.snapshot(filename="common.md")
}

///|
test "shared rules as data" (t : @test.Test) {
  t.write(shared().listing_json())
  t.snapshot(filename="common.json")
}

///|
test "dependencies of shared proof rules" (t : @test.Test) {
  t.write(shared().dependencies())
  t.snapshot(filename="common-dependencies.md")
}

///|
test "independently stated source kernel release roots" {
  load()
  let roots = release_roots()
  assert_eq(roots.length(), 4)
  for name, want in roots {
    let actual = thm(name)
    assert_true(@kernel.hyp(actual).is_empty(), msg=name)
    assert_true(@kernel.frees(@kernel.concl(actual)).is_empty(), msg=name)
    assert_true(@basics.aconv(@kernel.concl(actual), want), msg=name)
  }
  @testkit.check_axioms()
}

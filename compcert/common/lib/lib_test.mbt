///|
test "the port's lemmas are theorems, with no new axioms" {
  @lib.load()
  @testkit.check_axioms()
}

///|
/// The theory listing: __snapshot__/theory.txt. It changes whenever a
/// definition or statement does, so a review sees every such change.
test "theory listing" (t : @test.Test) {
  t.write(@lib.listing())
  t.snapshot(filename="theory.txt")
}

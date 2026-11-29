///|
test "the port's lemmas are theorems, with no new axioms" {
  @common.load()
  @testkit.check_axioms()
}

///|
/// The theory listing: __snapshot__/theory.txt (common/ only; lib/ has
/// its own).
test "theory listing" (t : @test.Test) {
  t.write(@common.listing())
  t.snapshot(filename="theory.txt")
}

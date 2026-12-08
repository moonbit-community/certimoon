///|
/// The Cminor declarations in dependency order.
test "Cminor theory listing" (t : @test.Test) {
  t.write(@cminor.listing())
  t.snapshot(filename="theory.txt")
}

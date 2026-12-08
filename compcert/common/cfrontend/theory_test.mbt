///|
/// The Ctypes declarations in dependency order.
test "Ctypes theory listing" (t : @test.Test) {
  t.write(@cfrontend.listing())
  t.snapshot(filename="theory.txt")
}

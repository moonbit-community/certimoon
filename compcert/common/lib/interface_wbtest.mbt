///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory listing" (t : @test.Test) {
  load()
  assert_true(@kernel.trusted_theories().any(name => name == "CompCert/lib"))
  assert_eq(port.index(), interface_index)
  t.write(listing())
  t.snapshot(filename="theory.txt")
}

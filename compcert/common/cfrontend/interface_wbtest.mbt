///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory listing" (t : @test.Test) {
  load()
  assert_true(@kernel.trusted_theories().any(name => name == "CompCert/cfrontend"))
  assert_eq(
    @term_syntax.parse_type("Clight_program"),
    @term_syntax.parse_type("Ctypes_program[Clight_function]"),
  )
  assert_eq(port.index(), interface_index)
  t.write(listing())
  t.snapshot(filename="theory.txt")
}

///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory listing" (t : @test.Test) {
  load()
  assert_true(@kernel.trusted_theories().any(name => name == "CompCert/cminor"))
  assert_eq(
    @term_syntax.parse_type("Cminor_program"),
    @term_syntax.parse_type("Program[Fundef[Cminor_function], Unit]"),
  )
  assert_eq(port.index(), interface_index)
  t.write(listing())
  t.snapshot(filename="theory.txt")
}

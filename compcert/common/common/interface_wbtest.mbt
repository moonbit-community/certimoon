///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory listing" (t : @test.Test) {
  load()
  assert_true(@kernel.trusted_theories().any(name => name == "CompCert/common"))
  assert_eq(
    @term_syntax.parse_type("Switch_table"),
    @term_syntax.parse_type("List[(Int, Num)]"),
  )
  assert_eq(port.index(), interface_index)
  t.write(listing())
  t.snapshot(filename="theory.txt")
}

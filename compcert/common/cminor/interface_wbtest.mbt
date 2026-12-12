///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory" {
  load()
  assert_true(@kernel.trusted_theories().any(name => name == "CompCert/cminor"))
  assert_false(@theory.is_loading("CompCert/cminor"))
  assert_true(@kernel.hyp(thm("cminor_semantics_receptive")).is_empty())
  assert_eq(
    @term_syntax.parse_type("Cminor_program"),
    @term_syntax.parse_type("Program[Fundef[Cminor_function], Unit]"),
  )
  assert_eq(port.aliases(), interface_aliases)
}

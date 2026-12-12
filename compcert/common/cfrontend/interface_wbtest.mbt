///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory" {
  load()
  assert_true(@kernel.trusted_theories().any(name => name == "CompCert/cfrontend"))
  assert_false(@theory.is_loading("CompCert/cfrontend"))
  assert_true(@kernel.hyp(thm("clight_semantics_receptive")).is_empty())
  assert_eq(
    @term_syntax.parse_type("Clight_program"),
    @term_syntax.parse_type("Ctypes_program[Clight_function]"),
  )
  assert_eq(port.aliases(), interface_aliases)
}

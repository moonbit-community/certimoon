///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory" {
  load()
  @testkit.check_axioms()
  assert_true(@kernel.trusted_theories().any(name => name == "Coinduction"))
  assert_false(@theory.is_loading("Coinduction"))
  assert_true(@kernel.hyp(thm("forever_cycle")).is_empty())
  assert_eq(export_meta(), interface_meta)
}

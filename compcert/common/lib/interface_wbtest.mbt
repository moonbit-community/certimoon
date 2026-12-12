///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory" {
  load()
  assert_true(@kernel.trusted_theories().any(name => name == "CompCert/lib"))
  assert_false(@theory.is_loading("CompCert/lib"))
  assert_true(@kernel.hyp(thm("pos_to_num_pos")).is_empty())
  assert_eq(port.aliases(), interface_aliases)
}

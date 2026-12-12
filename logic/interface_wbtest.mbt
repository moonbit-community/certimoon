///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory" {
  load()
  for name in ["WasmCert", "WasmLogic"] {
    assert_true(@kernel.trusted_theories().any(t => t == name))
    assert_false(@theory.is_loading(name))
  }
  assert_true(@kernel.hyp(thm("fact_closed")).is_empty())
  assert_true(program_defs().length() > 0)
  assert_true(curry_rules.length() > 0)
  assert_eq(export_meta(), interface_meta)
}

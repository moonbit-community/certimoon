///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory" {
  load()
  assert_true(@kernel.trusted_theories().any(name => name == "WasmCert"))
  assert_true(@theory.get_store("WasmCert").unwrap().len() > 0)
  assert_true(@kernel.hyp(thm("reduce_decompose")).is_empty())
  assert_true(def_thms.length() > 0)
  assert_true(definitions().length() > 0)
  assert_eq(export_meta(), interface_meta)
}

///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory" {
  load()
  for name in ["WasmCert", "WasmLogic", "tlsf"] {
    assert_true(@kernel.trusted_theories().any(t => t == name))
    assert_false(@theory.is_loading(name))
  }
  assert_true(@kernel.hyp(thm("tlsf_full_malloc_api_free")).is_empty())
  assert_eq(extension().export_meta(), interface_meta)
}

///|
test "verify rejects a kernel with imported interfaces" {
  load()
  let previous = @theory.fast_load.val
  defer { @theory.fast_load.val = previous }
  try verify() catch {
    e => assert_true(e.to_string().contains("fast-loaded theory interfaces"))
  } noraise {
    _ => fail("verify accepted imported theories")
  }
}

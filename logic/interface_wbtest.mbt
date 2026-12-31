///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory" {
  load()
  for name in ["WasmCert", "WasmLogic"] {
    assert_true(@kernel.trusted_theories().any(t => t == name))
    assert_true(@theory.get_store(name).unwrap().len() > 0)
  }
  assert_false(in_load.val)
  assert_true(@kernel.hyp(thm("fact_closed")).is_empty())
  assert_true(program_defs().length() > 0)
  assert_true(curry_rules.length() > 0)
  assert_eq(export_meta(), interface_meta)
}

///|
test "fast-loaded WasmLogic exposes parameterized loop rules" {
  load()
  assert_true(@kernel.trusted_theories().any(t => t == "WasmLogic"))
  let exported = names()
  for name in ["sl_loop_p_st_g", "sl_br_top_st_g"] {
    assert_true(exported.contains(name), msg=name)
    assert_true(@kernel.hyp(thm(name)).is_empty(), msg=name)
  }
}

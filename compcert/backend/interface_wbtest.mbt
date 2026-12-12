///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory" {
  load()
  for pkg in ["lib", "common", "cminor", "cfrontend", "backend"] {
    let name = "CompCert/" + pkg
    assert_true(@kernel.trusted_theories().any(t => t == name))
    assert_false(@theory.is_loading(name))
  }
  assert_true(@kernel.hyp(thm("cshmgen_transf_program_correct")).is_empty())
  assert_eq(
    @term_syntax.parse_type("Asm_program"),
    @term_syntax.parse_type("Program[Fundef[Asm_function], Unit]"),
  )
  assert_eq(
    @term_syntax.parse_type("Cminorgen_callstack"),
    @term_syntax.parse_type("List[Cminorgen_frame]"),
  )
  for name in ["selectop_eval_compu", "selectlong_eval_cmpl", "selection_eval_sel_unop"] {
    assert_true(@kernel.hyp(thm(name)).is_empty())
  }
  assert_eq(port.aliases(), interface_aliases)
}

///|
test "the imported large datatypes retain every constructor inequality" {
  load()
  for datatype in [("operation", 94), ("asm_instruction", 168)] {
    let (name, count) = datatype
    let distinct = @ind_types.distinctness(name)
    let pairs = @basics.conjuncts(@kernel.concl(distinct))
    assert_eq(pairs.length(), count * (count - 1) / 2)
  }
}

///|
test "full replay rejects a kernel with imported interfaces" {
  load()
  let previous = @theory.fast_load.val
  defer { @theory.fast_load.val = previous }
  try verify() catch {
    e => assert_true(e.to_string().contains("fast-loaded theory interfaces"))
  } noraise {
    _ => fail("verify accepted imported theories")
  }
}

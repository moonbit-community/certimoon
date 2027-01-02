///|
test "instruction and theorem listing" (t : @test.Test) {
  t.write(listing())
  t.snapshot(filename="theory.md")
}

///|
test "machine-readable theory" (t : @test.Test) {
  t.write(listing_json())
  t.snapshot(filename="theory.json")
}

///|
test "proof dependencies" (t : @test.Test) {
  t.write(dependencies())
  t.snapshot(filename="dependencies.md")
}

///|
test "each release theorem is closed and matches its independent statement" {
  load()
  let goals = release_roots()
  let bool_ty = @quote.elab_type(@quote.qty("Bool"))
  assert_eq(goals.length(), 14)
  for
    name in [
      "se_address_source_code", "se_address_source_total", "se_read_source_code",
      "se_read_source_total", "se_write_source_code", "se_write_source_total",
      "se_write_be_source_code", "se_write_be_source_total", "se_clear_source_code",
      "se_clear_source_total", "se_copy_source_code", "se_copy_source_total",
      "se_write16_source_code", "se_write16_source_total",
    ] {
    assert_true(goals.contains(name), msg=name)
    let proof = thm(name)
    assert_true(@kernel.hyp(proof).is_empty(), msg=name)
    assert_true(@basics.aconv(goals[name], @kernel.concl(proof)), msg=name)
    assert_true(@kernel.frees(goals[name]).is_empty(), msg=name)
    assert_eq(@kernel.type_of(goals[name]), bool_ty, msg=name)
  }
  @testkit.check_axioms()
}

///|
test "all 7 source inline-WAT memory kernels have closed total-correctness theorems" {
  load()
  for
    (name, func) in [
      ("address", address_func),
      ("read", read_func),
      ("write", write_func),
      ("write_be", write_be_func),
      ("clear", clear_func),
      ("copy", copy_func),
      ("write16", write16_func),
    ] {
    let code_th = thm("se_" + name + "_source_code")
    assert_true(@kernel.hyp(code_th).is_empty(), msg=name + "_code")
    assert_true(
      @basics.aconv(@equal.rhs(@kernel.concl(code_th)), func.code_term()),
      msg=name + "_code_rhs",
    )
    let total_th = thm("se_" + name + "_source_total")
    assert_true(@kernel.hyp(total_th).is_empty(), msg=name + "_total")
    assert_true(
      @kernel.frees(@kernel.concl(total_th)).is_empty(),
      msg=name + "_total_frees",
    )
    let body = @basics.strip_forall(@kernel.concl(total_th)).1
    let conjs = @basics.conjuncts(body).to_array()
    assert_eq(conjs.length(), 3, msg=name + "_conjs")
    assert_eq(@logic.head_name(conjs[2]), "sl_total_g", msg=name + "_sl_total_g")
  }
  @testkit.check_axioms()
}

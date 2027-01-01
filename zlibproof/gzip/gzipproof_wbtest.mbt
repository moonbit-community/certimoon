///|
test "the theory listing" (t : @test.Test) {
  t.write(listing())
  t.snapshot(filename="theory.md")
}

///|
test "the theory as data" (t : @test.Test) {
  t.write(listing_json())
  t.snapshot(filename="theory.json")
}

///|
test "what each theorem depends on" (t : @test.Test) {
  t.write(dependencies())
  t.snapshot(filename="dependencies.md")
}

///|
test "release closure and independently stated roots" {
  load()
  check_closure()
  let roots = release_roots()
  assert_eq(roots.length(), 16)
  for name, want in roots {
    let actual = thm(name)
    assert_true(@kernel.hyp(actual).is_empty(), msg=name)
    assert_true(@kernel.frees(@kernel.concl(actual)).is_empty(), msg=name)
    assert_true(@basics.aconv(@kernel.concl(actual), want), msg=name)
  }
  for
    (name, func) in [
      ("preflight", preflight_func),
      ("fixed", fixed_func),
      ("terminated", terminated_func),
      ("header_count", header_count_func),
      ("header_end", header_end_func),
      ("trailer", trailer_func),
      ("consumed", consumed_func),
    ] {
    let code_th = thm("gzip_" + name + "_source_code")
    assert_true(@kernel.hyp(code_th).is_empty(), msg=name + "_code")
    assert_true(
      @basics.aconv(@equal.rhs(@kernel.concl(code_th)), func.code_term()),
      msg=name + "_code_rhs",
    )
    let total_th = thm("gzip_" + name + "_source_total")
    assert_true(@kernel.hyp(total_th).is_empty(), msg=name + "_total")
    assert_true(
      @kernel.frees(@kernel.concl(total_th)).is_empty(),
      msg=name + "_total_frees",
    )
    let body = @basics.strip_forall(@kernel.concl(total_th)).1
    let conjs = @basics.conjuncts(body).to_array()
    assert_eq(conjs.length(), 3, msg=name + "_conjs")
    assert_eq(
      @logic.head_name(conjs[2]),
      "sl_total_g",
      msg=name + "_sl_total_g",
    )
  }
  @testkit.check_axioms()
}

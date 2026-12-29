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
test "shared SIMD Adler-32 update proof is closed and axiom-free" {
  let (_, _, safe, term) = update_proof()
  assert_true(@kernel.hyp(safe).is_empty())
  assert_eq(@kernel.hyp(term).length(), 1)
  let body = thm("adler_update_body")
  assert_true(@kernel.hyp(body).is_empty())
  assert_true(@kernel.frees(@kernel.concl(body)).is_empty())
  @testkit.check_axioms()
}

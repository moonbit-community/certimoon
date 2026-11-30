///|
test "backend theory listing" (t : @test.Test) {
  t.write(@compcert_backend.listing())
  t.snapshot(filename="theory.txt")
}

///|
test "backend theorems are closed and use the approved axioms" {
  let _ = @compcert_backend.verify()
}

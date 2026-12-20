///|
test "the theory listing" (t : @test.Test) {
  t.write(@zlibproof.listing())
  t.snapshot(filename="theory.md")
}

///|
test "the theory as data" (t : @test.Test) {
  t.write(@zlibproof.listing_json())
  t.snapshot(filename="theory.json")
}

///|
test "what each theorem depends on" (t : @test.Test) {
  t.write(@zlibproof.dependencies())
  t.snapshot(filename="dependencies.md")
}

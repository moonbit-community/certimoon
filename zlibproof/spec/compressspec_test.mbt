///|
test "the theory listing" (t : @test.Test) {
  t.write(@compressspec.listing())
  t.snapshot(filename="theory.md")
}

///|
test "the theory as data" (t : @test.Test) {
  t.write(@compressspec.listing_json())
  t.snapshot(filename="theory.json")
}

///|
test "what each theorem depends on" (t : @test.Test) {
  t.write(@compressspec.dependencies())
  t.snapshot(filename="dependencies.md")
}

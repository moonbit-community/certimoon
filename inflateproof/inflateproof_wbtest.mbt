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
test "shared proof rules" (t : @test.Test) {
  t.write(shared().listing())
  t.snapshot(filename="common.md")
}

///|
test "shared rules as data" (t : @test.Test) {
  t.write(shared().listing_json())
  t.snapshot(filename="common.json")
}

///|
test "dependencies of shared proof rules" (t : @test.Test) {
  t.write(shared().dependencies())
  t.snapshot(filename="common-dependencies.md")
}

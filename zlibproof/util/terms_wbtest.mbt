///|
test "typed region preserves cell offsets, frame and star association" {
  @logic.load()
  let gs = @logic.tm("(gs : List[Value])")
  let ms = @logic.tm("(ms : Num)")
  let fp = @logic.tm("(fp : \{@logic.rty})")
  let p = @logic.tm(as_word("p"))
  let x = @logic.tm(as_word("x"))
  let offsets = [0, 4]
  let parts = offsets.map(off => cell_term(p, off, x))
  let actual = region_parts_term(gs, ms, parts, fp)
  let expected = @logic.tm(
    region_parts(offsets.map(off => cell("p", off, "x"))),
  )
  assert_true(@basics.aconv(actual, expected))
  assert_true(
    @basics.aconv(
      region_parts_term(gs, ms, [], fp),
      @logic.tm(region_parts([])),
    ),
  )
}

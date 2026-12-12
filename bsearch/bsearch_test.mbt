///|
test "runtime: binary_search handles empty, singleton, boundaries, and duplicates" {
  let empty : FixedArray[UInt] = []
  assert_eq(@bsearch.binary_search(empty, 0U), -1)

  let single : FixedArray[UInt] = [42U]
  assert_eq(@bsearch.binary_search(single, 42U), 0)
  assert_eq(@bsearch.binary_search(single, 41U), -1)
  assert_eq(@bsearch.binary_search(single, 43U), -1)

  let xs : FixedArray[UInt] = [1U, 3U, 5U, 7U, 9U, 0xFFFFFFFFU]
  assert_eq(@bsearch.binary_search(xs, 0U), -1)
  assert_eq(@bsearch.binary_search(xs, 1U), 0)
  assert_eq(@bsearch.binary_search(xs, 5U), 2)
  assert_eq(@bsearch.binary_search(xs, 6U), -1)
  assert_eq(@bsearch.binary_search(xs, 9U), 4)
  assert_eq(@bsearch.binary_search(xs, 0xFFFFFFFFU), 5)

  let dups : FixedArray[UInt] = [2U, 4U, 4U, 4U, 8U]
  let idx = @bsearch.binary_search(dups, 4U)
  assert_true(idx >= 1 && idx <= 3 && dups[idx] == 4U)
}

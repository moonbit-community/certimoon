///|
fn define_huffman() -> Unit raise {
  def(
    "count",
    "count((lens : \{ns}), d) == (if d == 0 { 0 } else { LENGTH(FILTER((n : Num) => n == d, lens)) })",
  )
  prim(
    "first",
    "first((lens : \{ns}), 0) == 0 && first(lens, SUC(d)) == 2 * (first(lens, d) + count(lens, d))",
  )
  def(
    "code_space",
    "code_space(lens, d) == first(lens, d) + count(lens, d)",
    doc="Occupied slots at depth d. Equality with 2^d means no slots remain. An oversubscribed tree exceeds that number even if it overflowed at an earlier depth.",
  )
  def(
    "tree_complete", "tree_complete(lens, d) == (ALL((x : Num) => x <= d, lens) && code_space(lens, d) == EXP(2, d))",
  )
  def(
    "tree_singleton", "tree_singleton(lens) == (ALL((x : Num) => x <= 1, lens) && count(lens, 1) == 1)",
  )
  def(
    "valid_code_tree", "valid_code_tree(lens) == (LENGTH(lens) == 19 && tree_complete(lens, 7))",
  )
  def(
    "valid_litlen_tree", "valid_litlen_tree(lens) == (256 < LENGTH(lens) && !(EL(256, lens) == 0) && (tree_complete(lens, 15) || tree_singleton(lens)))",
  )
  def(
    "valid_distance_tree", "valid_distance_tree(lens) == (tree_complete(lens, 15) || tree_singleton(lens) || ALL((x : Num) => x == 0, lens))",
  )
  prim(
    "symbol_at",
    (
      #|(symbol_at : (List[Num], Num, Num, Num) -> Num)(NIL, d, rank, i) == i &&
      #|symbol_at(CONS(x, xs), d, rank, i) ==
      #|  (if x == d && rank == 0 { i } else { symbol_at(xs, d, if x == d { rank - 1 } else { rank }, i + 1) })
    ),
    on="list",
  )
  prim(
    "huff_search",
    (
      $|(huff_search : (Num, \{bs}, Num, \{ns}, Num, Num) -> (Num, Num))(0, input, p, lens, d, c) == (0, 0) &&
      #|huff_search(SUC(n), input, p, lens, d, c) ==
      #|  (if !in_bits(input, p, 1) { (0, 0) } else {
      #|    ((code : Num) => if first(lens, d) <= code && code < first(lens, d) + count(lens, d) {
      #|      (symbol_at(lens, d, code - first(lens, d), 0), p + 1)
      #|    } else { huff_search(n, input, p + 1, lens, d + 1, code) })(2 * c + stream_bit(input, p))
      #|  })
    ),
    doc="Read one bit at a time, most significant code bit first. A zero next cursor signals truncation or an unassigned code.",
  )
  def(
    "decode_symbol", "decode_symbol(input, p, lens, depth) == huff_search(depth, input, p, lens, 1, 0)",
  )
}

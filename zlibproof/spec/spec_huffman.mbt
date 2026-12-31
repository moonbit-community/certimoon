///|
fn define_huffman() -> Unit raise {
  def_q(
    "count",
    q(
      (
        #|count((lens : List[Num]), d) ==
        #|  (if d == 0 { 0 } else { LENGTH(FILTER((n : Num) => n == d, lens)) })
      ),
    ),
  )
  prim_q(
    "first",
    q(
      (
        #|first((lens : List[Num]), 0) == 0 &&
        #|  first(lens, SUC(d)) == 2 * (first(lens, d) + count(lens, d))
      ),
    ),
  )
  def_q(
    "code_space",
    q("code_space(lens, d) == first(lens, d) + count(lens, d)"),
    doc="Occupied slots at depth d. Equality with 2^d means no slots remain. An oversubscribed tree exceeds that number even if it overflowed at an earlier depth.",
  )
  def_q(
    "tree_complete",
    q(
      (
        #|tree_complete(lens, d) ==
        #|  (ALL((x : Num) => x <= d, lens) && code_space(lens, d) == EXP(2, d))
      ),
    ),
  )
  def_q(
    "tree_singleton",
    q(
      (
        #|tree_singleton(lens) == (ALL((x : Num) => x <= 1, lens) && count(lens, 1) == 1)
      ),
    ),
  )
  def_q(
    "valid_code_tree",
    q("valid_code_tree(lens) == (LENGTH(lens) == 19 && tree_complete(lens, 7))"),
  )
  def_q(
    "valid_litlen_tree",
    q(
      (
        #|valid_litlen_tree(lens) ==
        #|  (256 < LENGTH(lens) && !(EL(256, lens) == 0) &&
        #|  (tree_complete(lens, 15) || tree_singleton(lens)))
      ),
    ),
  )
  def_q(
    "valid_distance_tree",
    q(
      (
        #|valid_distance_tree(lens) ==
        #|  (tree_complete(lens, 15) || tree_singleton(lens) ||
        #|  ALL((x : Num) => x == 0, lens))
      ),
    ),
  )
  lift_symbol_at()
  prim_q(
    "huff_search",
    q(
      (
        #|(huff_search : (Num, List[Word[8]], Num, List[Num], Num, Num) -> (Num, Num))(0, input, p,
        #|  lens, d, c) == (0, 0) &&
        #|huff_search(SUC(n), input, p, lens, d, c) ==
        #|  (if !in_bits(input, p, 1) { (0, 0) } else {
        #|    ((code : Num) => if first(lens, d) <= code && code < first(lens, d) + count(lens, d) {
        #|      (symbol_at(lens, d, code - first(lens, d), 0), p + 1)
        #|    } else { huff_search(n, input, p + 1, lens, d + 1, code) })(2 * c + stream_bit(input, p))
        #|  })
      ),
    ),
    doc="Read one bit at a time, most significant code bit first. A zero next cursor signals truncation or an unassigned code.",
  )
  def_q(
    "decode_symbol",
    q(
      (
        #|decode_symbol(input, p, lens, depth) == huff_search(depth, input, p, lens, 1, 0)
      ),
    ),
  )
}

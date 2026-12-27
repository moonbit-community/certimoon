// Shared test-only proof support for the two concrete Wasm closures.

///|
using @logic { seq, ths, tm, thm, have }

///|
using @proofutil {
  bs,
  arw,
  rw,
  hol_list,
  specialize,
  star_rules,
  as_word,
  strip,
  exs,
}

///|
let mem_type = "(Limit_t,List[Word[8]])"

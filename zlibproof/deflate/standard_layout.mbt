// Only the six control cells are owned in the first 64 bytes. The
// Standard matcher also owns the halfword links between heads and trees.

///|
let std_scratch = "(scratch : \{word_list})"
///|
let std_scratch0 = "(scratch0 : \{word_list})"
///|
let std_tree_ptr = "word_add(\{wp},word(327744))"

// Next-code bound and increment step for canonical Huffman code assignment.

///|
fn std_assign() -> Unit raise {
  let ls = "(ls : List[Num])"
  let i = "(i : Num)"
  let d = "EL(\{i},\{ls})"
  let c = "enc_next_code(\{ls},\{i},\{d})"
  let condition = "LENGTH(\{ls}) <= 286 && \{i} < LENGTH(ls) && 0 < \{d} && \{d} <= 15"
  let facts = "∀ ls : List[Num], ∀ i : Num, "
  let _ = lemma(
    "enc_next_i32",
    facts +
    condition +
    " → \{c} < 4294967296 && " +
    "enc_next_code(ls,SUC(i),\{d}) == \{c}+1",
    seq([
      strip(),
      get_fact("enc_space_i32", [ls, d]),
      get_fact(
        "dynamic_symbol_rank",
        [ls, i, d, "0"],
        tac=seq([arw([]), @int.asm_arith_tac]),
      ),
      get_fact("enc_next_step", [ls, i, d]),
      have("!(\{d} == 0)", @int.asm_arith_tac),
      arw([]),
      both([thm("enc_next_code"), thm("code_space")]),
      @int.asm_arith_tac,
    ]),
  )
}

// Preservation of header field prefix words while appending validated RLE runs.

///|
fn check_keep_rules() -> Unit raise {
  let check_keep = "∀ b : Num, b <= \{check_nc} → EL(b,\{check_ws}) == EL(b,\{check_initial})"
  let _ = lemma(
    "enc_check_keep",
    "∀ nc : Num, ∀ ws : \{word_list}, ∀ fields0 : \{word_list}, ∀ i : Num, ∀ q : Word[32], " +
    "(\{check_keep}) && nc+1+i < LENGTH(ws) → (∀ b : Num, b <= nc → EL(b,list_update(ws,nc+1+i,q)) == EL(b,fields0))",
    seq([
      strip(),
      have(
        "!((b : Num) == \{check_nc}+1+\{stream_i}) && !(nc+1+i == b) && b < LENGTH(\{check_ws})",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      asimp([thm("el_list_update_other")]),
    ]),
  )
}

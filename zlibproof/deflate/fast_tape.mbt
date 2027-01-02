// The i32 stores address the next unused word. The suffix remains
// arbitrary, including when a later capacity check rejects the block.

///|
let fast_pool = "(pool : \{word_list})"

///|
let fast_tp = "(tp : Word[32])"

///|
fn tape_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let e = "APPEND(MAP(enc_token_word,\{fast_ts}),\{fast_pool})"
  let j = "LENGTH(\{fast_ts})"
  let _ = lemma(
    "enc_tape_push",
    "∀ ws : \{word_list}, ∀ pool : \{word_list}, ∀ x : Word[32], " +
    "!(LENGTH(pool) == 0) → list_update(APPEND(ws,pool),LENGTH(ws),x) == APPEND(ws,CONS(x,TL(pool))) && " +
    "LENGTH(TL(pool))+1 == LENGTH(pool)",
    seq([
      strip(),
      get_fact("nonempty_cons", [fast_pool], tac=arw([])),
      arw([thm("list_update_split"), l("TL"), l("LENGTH"), a("ADD1")]),
    ]),
  )
  let _ = lemma(
    "enc_tape_snoc",
    "∀ ts : \{token_list}, ∀ pool : \{word_list}, ∀ u : FixedToken, " +
    "!(LENGTH(pool) == 0) → list_update(\{e},\{j},enc_token_word(u)) == " +
    "APPEND(MAP(enc_token_word,APPEND(ts,[u])),TL(pool)) && LENGTH(TL(pool))+1 == LENGTH(pool)",
    seq([
      gen(),
      @tactics.disch_tac,
      @tactics.mp_tac(
        at("enc_tape_push", [
          "MAP(enc_token_word,\{fast_ts})",
          fast_pool,
          "enc_token_word(\{fast_u})",
        ]),
      ),
      arw([
        l("LENGTH_MAP"),
        l("MAP_APPEND"),
        @equal.gsym(l("APPEND_ASSOC")),
        l("APPEND"),
        l("MAP"),
      ]),
    ]),
  )
  let _ = lemma(
    "enc_tape_el",
    "∀ ts : \{token_list}, ∀ pool : \{word_list}, ∀ i : Num, " +
    "i < LENGTH(ts) → EL(i,\{e}) == enc_token_word(EL(i,ts))",
    seq([strip(), arw([l("EL_APPEND"), l("LENGTH_MAP")]), asimp([l("EL_MAP")])]),
  )
}

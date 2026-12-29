// Split ownership at the history boundary. On the first iteration it
// lies in the optional dictionary. Thereafter it lies entirely within
// the already consumed source, which has at least 32 KiB of data.

///|
let window_data = "enc_window(\{fast_seed_bytes},\{lead})"

///|
fn window_rules() -> Unit raise {
  let l = @lists.thm
  let w = @words.thm
  let seed = fast_seed_bytes
  let ns = "LENGTH(\{seed})"
  let p = "(p : Word[32])"
  let i = "(\{chunk}-32768)"
  let base = "word_add(\{p},word(\{i}))"
  let view = "drop(\{i},\{xs})"
  let prior = "take(\{i},\{xs})"
  let _ = lemma("enc_window_slice","∀ p : Word[32], ∀ xs : \{bs}, val(p)+LENGTH(xs) <= 4294967296 → "+
    "val(\{base})+LENGTH(\{view}) <= 4294967296 && "+
    "pts(val(p),xs) == star(pts(val(\{base}),\{view}),pts(val(p),\{prior}))",
    seq([gen(),@tactics.disch_tac,@tactics.mp_tac(@bool.ispec(tm(p),w("VAL_BOUND"))),rw([w("DIMINDEX_32")]),calc(),
      @tactics.disch_tac,get_fact("enc_dest",[p,i]),have("\{i} <= \{chunk}",@int.arith_tac),
      @tactics.mp_tac(@equal.ap_term(tm("pts(val(\{p}))"),at("bulk_join",[xs,i]))),
      rw([thm("pts_split"),thm("length_drop")]),asimp([thm("length_take")]),
      @tactics.disch_then(t=>rw([@equal.gsym(t)])),rw(star_rules()),@int.asm_arith_tac]))
  def("enc_window","\{window_data} == (if \{start} == 0 { drop(\{ns}-32768,seed) } else { drop(\{start}-32768,lead) })")
  let req = "(!(\{start} == 0) → 32768 <= \{start})"
  let vars = "∀ seed : \{bs}, ∀ lead : \{bs}, "
  let win = window_data
  let size = span_length(ns,start)
  let ptr = span_pointer(ns,start)
  let ok = "APPEND(seed,lead) == APPEND(past,\{win})"
  let _ = lemma("enc_window_history",vars+"\{req} → LENGTH(\{win}) == \{size} && LENGTH(\{win}) <= 32768 && "+
    "(∃ past : \{bs}, \{ok})",
    seq([gen(),@tactics.disch_tac,@class.asm_cases_tac(tm("\{start} == 0")),arw([thm("enc_window"),thm("length_drop")]),
      @tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([
        solve(@int.asm_arith_tac),solve(seq([@class.cond_cases_tac,arw([]),@int.asm_arith_tac])),
        solve(seq([have("\{lead} == NIL",arw([@equal.gsym(l("LENGTH_EQ_NIL"))])),
          exs(["take(\{ns}-32768,\{seed})"]),arw([thm("bulk_join"),l("APPEND_NIL")])])),
        seq([exs(["APPEND(\{seed},take(\{start}-32768,\{lead}))"]),rw([@equal.gsym(l("APPEND_ASSOC")),thm("bulk_join")])]),
      ]))]))
  let own = "star(pts(val(\{hp}),\{seed}),pts(val(\{src}),\{lead}))"
  let _ = lemma("enc_window_memory",vars+"∀ hp : Word[32], ∀ src : Word[32], "+
    "val(hp)+\{ns} <= 4294967296 && val(src)+\{start} <= 4294967296 → "+
    "val(\{ptr})+LENGTH(\{win}) <= 4294967296 && (∃ fr : \{hprop}, \{own} == star(pts(val(\{ptr}),\{win}),fr))",
    @tactics.thenl(seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @class.asm_cases_tac(tm("\{start} == 0")),arw([thm("enc_window")])]),
      @list.List([
        seq([get_fact("enc_window_slice",[hp,seed]),arw([]),
          exs(["star(pts(val(\{hp}),take(\{ns}-32768,\{seed})),pts(val(\{src}),\{lead}))"]),rw(star_rules())]),
        seq([get_fact("enc_window_slice",[src,lead]),arw([]),
          exs(["star(pts(val(\{hp}),\{seed}),pts(val(\{src}),take(\{start}-32768,\{lead})))"]),rw(star_rules())]),
      ])),kind="theorem")
}

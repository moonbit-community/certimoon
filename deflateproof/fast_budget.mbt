// Charge each call against the size of the remaining Store stream.
// The unused bits of the carry are never charged as a whole byte.

///|
fn budget_rules() -> Unit raise {
  let l = @lists.thm
  let r = "(r : Num)"
  let q = "(q : Num)"
  let h = "(h : Num)"
  let b = "(b : Num)"
  let trailer = "(trailer : Num)"
  let total = "\{h}+LENGTH(spec_store_blocks(\{source}))"
  let rem = "LENGTH(spec_store_blocks(\{xs}))"
  let tail = "LENGTH(spec_store_blocks(\{rest}))"
  let room = "(\{total}-\{rem})"
  let vars = "∀ input : \{bs}, ∀ xs : \{bs}, ∀ h : Num, ∀ q : Num, ∀ r : Num, ∀ b : Num, ∀ trailer : Num, "
  let limit = "deflate_bound(\{source_len},\{h}+\{trailer})"
  let paid = "enc_budget(input,xs,h,q,r)"
  let cost = "fast_cost(\{is_end},\{r},\{plen},\{b})"
  let qnext = "(\{q}+FST(\{cost}))"
  let rnext = "SND(\{cost})"
  def("enc_budget","\{paid} == (r < 8 && 8*q+r+8*\{rem} <= 8*(\{total}))")
  let _ = lemma("enc_budget_init","∀ input : \{bs}, ∀ h : Num, enc_budget(input,input,h,h,0)",
    seq([rw([thm("enc_budget")]),@int.arith_tac]))
  let _ = lemma("enc_budget_size","∀ input : \{bs}, ∀ h : Num, ∀ trailer : Num, \{limit} == \{total}+\{trailer}",
    seq([rw([thm("store_bound_extra"),thm("store_blocks_length")]),@int.arith_tac]))
  let _ = lemma("enc_budget_peel","∀ xs : \{bs}, \{rem} == \{unit_len}+(if \{is_end} { 0 } else { \{tail} })",
    seq([gen(),@tactics.mp_tac(@bool.conjunct1(at("enc_peel",[xs,"0"]))),
      @class.asm_cases_tac(tm(is_end)),arw([]),@tactics.disch_then(t=>rw([t,thm("store_block_length"),l("LENGTH_APPEND")])),@int.asm_arith_tac]))
  let end_ = "\{qnext}+\{trailer} <= \{limit}"
  let next = "enc_budget(input,\{rest},h,\{qnext},\{rnext})"
  let _ = lemma("enc_budget_step",vars+"\{paid} → \{rnext} < 8 && \{end_} && "+
    "(if \{is_end} { \{rnext} == 0 } else { \{next} })",
    seq([gen(),rw([thm("enc_budget"),thm("enc_budget_size")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.mp_tac(at("fast_cost_bound",[is_end,r,q,room,plen,b])),
      @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,
        seq([@tactics.mp_tac(at("enc_budget_peel",[xs])),
          @class.asm_cases_tac(tm(is_end)),arw([]),@int.asm_arith_tac])])),
    ]),kind="theorem",doc="Both price choices preserve the cumulative bit budget. The final flush fits together with the trailer, including on empty input.")
  let _ = lemma("enc_budget_preflight",vars+"∀ cap : Num, \{paid} && \{limit} <= cap → "+
    "FST(\{cost}) <= cap-q && trailer <= cap-\{qnext} && \{end_}",
    seq([strip(),@tactics.mp_tac(at("enc_budget_step",[source,xs,h,q,r,b,trailer])),arw([]),@int.asm_arith_tac]),kind="theorem")
  let _ = lemma("enc_fallback_nonempty","∀ hist : \{bs}, ∀ xs : \{bs}, ∀ ts : \{token_list}, ∀ r : Num, "+
    "enc_scan(hist,xs,LENGTH(xs),ts) && r < 8 && !fast_use_fixed(r,LENGTH(xs),enc_price(ts)) → 0 < LENGTH(xs)",
    seq([rw([thm("enc_scan"),thm("fast_use_fixed"),thm("fast_stored_size")]),strip(),@int.asm_arith_tac]))
}

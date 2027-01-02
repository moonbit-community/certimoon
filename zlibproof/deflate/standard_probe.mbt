// A successful candidate is certified by its compared bytes. No theorem
// about chain ordering, bucket contents or optimality is needed.

///|
let chain_best = "enc_chain_match(\{fast_hist},\{xs},\{scan_i},(n : Num),(delta : Word[32]))"
///|
let chain_from = "(from : Num)"
///|
fn chain_match_rules() -> Unit raise {
  let vars = "∀ hist : \{bs}, ∀ xs : \{bs}, ∀ i : Num, "
  def("enc_chain_match","\{chain_best} == (n <= 258 && (3 <= n → (∃ from : Num, from < \{search_cur} && "+
    "\{search_dist} <= 32768 && delta == word(\{search_dist}) && i+n <= LENGTH(xs) && enc_matched(hist,xs,i,from,n))))")
  let _ = lemma("enc_chain_none",vars+"∀ delta : Word[32], enc_chain_match(hist,xs,i,2,delta)",
    seq([rw([thm("enc_chain_match")]),calc(),rw([])]))
  let _ = lemma("enc_chain_verified",vars+"∀ from : Num, ∀ k : Num, from < \{search_cur} && \{search_dist} <= 32768 && "+
    "k <= 258 && i+k <= LENGTH(xs) && enc_matched(hist,xs,i,from,k) → "+
    "enc_chain_match(hist,xs,i,k,word(\{search_dist}))",
    seq([strip(),arw([thm("enc_chain_match")]),@tactics.disch_tac,exs([chain_from]),arw([])]))
}

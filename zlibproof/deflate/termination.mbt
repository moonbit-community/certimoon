///|
fn term_rules() -> Unit raise {
  let _ = lemma("enc_term_mono",
    module_vars+"∀ p : \{sassn}, ∀ ops : List[B_e], ∀ i : Num, ∀ j : Num, "+
    "i <= j → sl_term(fs,tabs,inst,p,ops,i) → sl_term(fs,tabs,inst,p,ops,j)",
    seq([rw([thm("sl_term")]),strip(),@tactics.match_mp_tac(thm("bounded_mono")),
      exs(["(i : Num)"]),arw([]),@tactics.first_assum(@tactics.match_mp_tac),exs(["(fr : \{hprop})"]),arw([])]))
  for (name,ty) in term_witness_types {term_witness_rule(name,ty)}
}
///|
let term_witness_types : Array[(String,String)] = [("num","Num"),("widths","List[Num]"),("word","Word[32]"),("bytes",bs),("words",word_list),("tokens",token_list),("fields",fast_fields_ty),("bool","Bool")]
///|
fn term_witness_rule(name : String,ty : String) -> Unit raise {
  let unfold = ["sl_term","keep","lift","star"].map(thm)
  let pred = "(\{ty},List[Value],List[Value],List[Value],Num,\{heap}) -> Bool"
  let _ = lemma("enc_term_ex_"+name,
    module_vars+"∀ q : \{pred}, ∀ ops : List[B_e], ∀ n : Num, "+
    "(∀ x : \{ty}, sl_term(fs,tabs,inst,q(x),ops,n)) → "+
    "sl_term(fs,tabs,inst,\{state_lambda}∃ x : \{ty}, q(x,vs,lc,gs,ms,h),ops,n)",
    seq([gen(),@tactics.disch_then(t=>seq([
      rw(unfold),strip(),@tactics.mp_tac(@bool.ispec(tm("(x : \{ty})"),t)),rw(unfold),
      @tactics.disch_then(s=>@tactics.match_mp_tac(s)),
      exs(["(fr : \{hprop})"]),arw([]),exs(["(j : Num)"]),arw([]),
      exs(["(h1 : \{heap})","(h2 : \{heap})"]),arw([]),
    ]))]))
}

// A byte count passed to CRC is an unsigned i32. A uniform bound for
// this call keeps the cost of one iteration independent of the prefix.

///|
fn term_rules() -> Unit raise {
  let _ = lemma("gterm_mono",
    module_vars+"∀ p : \{sassn}, ∀ ops : List[B_e], ∀ i : Num, ∀ j : Num, "+
    "i <= j → sl_term(fs,tabs,inst,p,ops,i) → sl_term(fs,tabs,inst,p,ops,j)",
    seq([rw([thm("sl_term")]),strip(),@tactics.match_mp_tac(thm("bounded_mono")),
      exs(["(i : Num)"]),arw([]),@tactics.first_assum(@tactics.match_mp_tac),exs(["(fr : \{hprop})"]),arw([])]))
  let unfold = ["sl_term","keep","lift","star"].map(thm)
  for (name,ty) in [("num","Num"),("word","Word[32]"),("bytes",bs)] {
    let pred = "(\{ty},List[Value],List[Value],List[Value],Num,\{heap}) -> Bool"
    let _ = lemma("gterm_ex_"+name,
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
}

///|
fn hide_iteration(term : @kernel.Thm) -> @kernel.Thm raise {
  let mut proof = term
  for v in (iter_vars+["prev : Word[32]"]).rev() {
    let x = tm("(\{v})")
    let a = @basics.strip_comb(@kernel.concl(proof)).1.to_array()
    let ty = if v.has_suffix("Num") { "num" } else if v.has_suffix(bs) { "bytes" } else { "word" }
    let rule = @bool.ispecl(@list.List(a[:3].to_owned()+[@kernel.mk_abs(x,a[3]),a[4],a[5]]),
      thm("gterm_ex_"+ty))
    proof = @bool.mp(@equal.beta_rule(rule),@bool.gen(x,proof))
  }
  proof
}

///|
fn loop_cost(iter : Iteration,term : @kernel.Thm,ok : @kernel.Thm) -> @kernel.Thm raise {
  let project = (t : @kernel.Thm) => {
    let (xs,_) = @basics.strip_forall(@kernel.concl(t))
    @tactics.accept_tac(@bool.genl(xs,@bool.disch_all(@bool.conjunct2(@bool.undisch(@bool.spec_all(t))))))
  }
  let total = @logic.total_g(iter.ranked,hide_iteration(term))
  @logic.loop_term(ok,total,tm(rank),tm(source_len),tm(init_state),project(iter.decrease),project(iter.enter))
}

///|
fn crc_cost(term : @kernel.Thm) -> @kernel.Thm raise {
  let a = @basics.strip_comb(@kernel.concl(term)).1.to_array()
  let rule = @bool.ispecl(@list.List(a+[tm("500000000000")]),thm("gterm_mono"))
  let bound = @tactics.prove(@basics.dest_imp(@kernel.concl(rule)).0,seq([
    @tactics.mp_tac(@bool.ispec(tm(as_word("word(\{crc_span})")),@words.thm("VAL_BOUND"))),
    rw([@words.thm("DIMINDEX_32")]),calc(),@int.arith_tac]))
  @bool.mp(@bool.mp(rule,bound),term)
}

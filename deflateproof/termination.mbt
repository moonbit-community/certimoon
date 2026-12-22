///|
/// The body proof keeps the offsets and committed prefix explicit.
/// Hide them at the loop boundary and rank by remaining input.
priv struct Iteration {
  ranked : @kernel.Thm
  safe : @kernel.Thm
  decrease : @kernel.Thm
  enter : @kernel.Thm
}

///|
fn rank_body(step : @kernel.Thm,fast~ : Bool = false) -> Iteration raise {
  let iter_vars = if fast {fast_step_vars.map(typed)} else {iter_vars}
  let iter_fields = if fast {fast_step_fields} else {iter_fields}
  let init_state = if fast {fast_step_init} else {init_state}
  let loop_state = if fast {fast_step_state} else {loop_state}
  let b = beta()
  let a = @basics.strip_comb(@kernel.concl(@bool.spec_all(step))).1.to_array()
  let labels = @basics.strip_comb(a[8]).1.to_array()
  let r = tm(rank)
  let args = a[:5].to_owned()+[
    @kernel.mk_abs(r,tm(loop_state("== \{rank}"))),@kernel.mk_abs(r,labels[0]),
    a[6],a[7],labels[1],tm(source_len),tm(init_state)]
  let rule = @equal.conv_rule(b,@bool.ispecl(@list.List(args),thm("crc_loop_safe")))
  let (all,points) = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0)
  let (dec,init) = @basics.dest_conj(points)
  let exact = @equal.conv_rule(b,step)
  let frozen = @tactics.prove(all,seq([@tactics.gen_tac]+Array::make(iter_vars.length(),@logic.intro_tac())+
    [@tactics.match_accept_tac(exact),@logic.show_goal("iteration")]))
  let project = seq([strip(),arw([]),exs(["\{chunk}"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([
      @int.asm_arith_tac,seq([exs(iter_fields),arw([])]),
    ])),@logic.show_goal("remaining input")])
  let decrease = @tactics.prove(dec,project)
  let enter = @tactics.prove(init,project)
  let safe = @bool.mp(rule,@bool.conj(frozen,@bool.conj(decrease,enter)))
  @logic.record(if fast {"enc_fast_blocks_loop"} else {"enc_blocks_loop"},@bool.gen_all(safe))
  {ranked:@bool.spec(r,frozen),safe,decrease,enter}
}

// Lift a uniform step bound through the existentially quantified
// components of the block loop invariant.

///|
fn term_rules() -> Unit raise {
  let _ = lemma("enc_term_mono",
    module_vars+"∀ p : \{sassn}, ∀ ops : List[B_e], ∀ i : Num, ∀ j : Num, "+
    "i <= j → sl_term(fs,tabs,inst,p,ops,i) → sl_term(fs,tabs,inst,p,ops,j)",
    seq([rw([thm("sl_term")]),strip(),@tactics.match_mp_tac(thm("bounded_mono")),
      exs(["(i : Num)"]),arw([]),@tactics.first_assum(@tactics.match_mp_tac),exs(["(fr : \{hprop})"]),arw([])]))
  let unfold = ["sl_term","keep","lift","star"].map(thm)
  for (name,ty) in [("num","Num"),("word","Word[32]"),("bytes",bs),("words",word_list),("tokens",token_list),("fields",fast_fields_ty),("bool","Bool")] {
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
}

///|
fn hide_iteration(term : @kernel.Thm,vars : Array[String]) -> @kernel.Thm raise {
  let mut proof = term
  for v in vars.rev() {
    let x = tm("(\{v})")
    let a = @basics.strip_comb(@kernel.concl(proof)).1.to_array()
    let ty = if v.has_suffix("Num") { "num" } else if v.has_suffix(bs) { "bytes" } else if v.has_suffix(word_list) { "words" } else { "word" }
    let rule = @bool.ispecl(@list.List(a[:3].to_owned()+[@kernel.mk_abs(x,a[3]),a[4],a[5]]),
      thm("enc_term_ex_"+ty))
    proof = @bool.mp(@equal.beta_rule(rule),@bool.gen(x,proof))
  }
  proof
}

///|
fn loop_cost(iter : Iteration,term : @kernel.Thm,ok : @kernel.Thm,fast~ : Bool = false) -> @kernel.Thm raise {
  let vars = if fast {fast_step_vars.map(typed)} else {iter_vars}
  let init_state = if fast {fast_step_init} else {init_state}
  let project = (t : @kernel.Thm) => {
    let (xs,_) = @basics.strip_forall(@kernel.concl(t))
    @tactics.accept_tac(@bool.genl(xs,@bool.disch_all(@bool.conjunct2(@bool.undisch(@bool.spec_all(t))))))
  }
  let total = @logic.total_g(iter.ranked,hide_iteration(term,vars))
  @logic.loop_term(ok,total,tm(rank),tm(source_len),tm(init_state),project(iter.decrease),project(iter.enter))
}


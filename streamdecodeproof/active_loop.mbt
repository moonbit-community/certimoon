// Request the loop invariant at a strictly smaller rank only on Br 1.
// Exiting the block continues with the starvation code. Return bypasses
// that code and supplies the function's final assertion directly.

///|
fn sd_total_piece(total : @kernel.Thm) -> Piece raise {
  let (safe, term) = @bool.conj_pair(
    @simp.pure_once_rewrite_rule(ths([thm("sl_total_g")]))(total),
  )
  { safe, term, }
}

///|
fn sd_with_pre(total : @kernel.Thm, entails : @kernel.Thm) -> Piece raise {
  let a = parts(@kernel.concl(total))
  let pre = parts(@kernel.concl(entails))[0]
  let entail = @simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(entails)
  let proof = sd_total_piece(total)
  let safe = @bool.ispecl(
    @list.List(a[:6].to_owned() + [pre] + a[6:9].to_owned()),
    thm("sl_pre_g"),
  )
  let term = @bool.ispecl(
    @list.List(a[1:4].to_owned() + [a[5], pre, a[6], a[9]]),
    thm("sl_term_pre"),
  )
  {
    safe: @bool.mp(safe, @bool.conj(entail, proof.safe)),
    term: @bool.mp(term, @bool.conj(entail, proof.term)),
  }
}

///|
fn sd_active_loop() -> Unit raise {
  let sa = @logic.sassn
  let ret = "(ret : \{sa})"
  let inv = "(ranked : \{family_ty})"
  let r = "(r : Num)"
  let bound = "(limit : Num)"
  let post = "sd_suffix_cases(\{ret},\{ret})"
  let jump = "sd_lower(\{inv},\{r})"
  let pre = "sd_lower(\{inv},\{bound}+1)"
  def(
    "sd_lower",
    "sd_lower(\{inv},\{r}) == (\{state_lambda}vs == NIL && (∃ t : Num, t < r && ranked(t,NIL,lc,gs,ms,h)))",
  )
  let pres = "sd_pass_invariant(\{inv},\{ret})"
  def(
    "sd_pass_invariant",
    "\{pres} == (∀ r : Num, sd_entails(ranked(r),sd_dispatch_cases(ret,\{post},\{jump})))",
    doc="Each ranked state must enable a concrete path. Its exact output must satisfy the return assertion, enable the starvation suffix, or re-establish the invariant at a smaller rank.",
  )
  let prefix = (name : String, dest : String) => {
    let sub = [(tm(dest), tm("(post : \{sa})"))]
    if name == "dispatch" {
      sub.push((tm(jump), tm("(jump : \{sa})")))
    }
    @kernel.inst_rule(
      @list.List(sub),
      @bool.undisch(@bool.spec_all(thm("sd_" + name + "_cases_total"))),
    )
  }
  let entry = sd_total_piece(prefix("entry", pre))
  let suffix = sd_total_piece(prefix("suffix", ret))
  let pass = prefix("dispatch", post)
  let rule = @simp.pure_once_rewrite_rule(ths([thm("sd_pass_invariant")]))(
    @kernel.assume_rule(tm(pres)),
  )
  let body = sd_with_pre(pass, @bool.spec(tm(r), rule))
  let a = parts(@kernel.concl(body.safe))
  let labels = parts(a[8])
  let args = a[:5].to_owned() +
    [tm(inv), tm("sd_lower(\{inv})"), a[6], a[7], labels[1], tm(bound), tm(pre)]
  let safe_rule = @bool.ispecl(@list.List(args), thm("sd_loop_safe"))
  let points = @basics.dest_conj(@basics.dest_imp(@kernel.concl(safe_rule)).0).1
  let ok = @tactics.prove(points, rw([thm("sd_lower")]))
  let safe = @bool.mp(safe_rule, @bool.conj(@bool.gen(tm(r), body.safe), ok))
  let terms = seq([
    rw([thm("sd_lower")]),
    gen,
    @tactics.disch_then(t => @tactics.accept_tac(@bool.conjunct2(t))),
  ])
  let term = @logic.loop_term(
    module_ok(),
    @logic.total_g(body.safe, body.term),
    tm(r),
    tm(bound),
    tm(pre),
    terms,
    terms,
  )
  let all = entry.then_(Piece::{ safe, term, }).then_(suffix)
  let fact = @kernel.assume_rule(tm(native_fact))
  let specs = @bool.mp(@bool.spec_all(thm("sd_module_specs")), fact)
  let total = @bool.prove_hyp(specs, @logic.total_g(all.safe, all.term))
  let actual = parts(@kernel.concl(total))[6]
  let code = thm("sd_step_body_code")
  assert_true(@basics.aconv(actual, @equal.rhs(@kernel.concl(code))))
  let folded = @simp.pure_once_rewrite_rule(ths([@equal.sym(code)]))(total)
  let closed = @bool.gen_all(
    @bool.disch(tm(native_fact), @bool.disch(tm(pres), folded)),
  )
  assert_true(@kernel.hyp(closed).is_empty())
  @logic.record(
    "sd_ranked_body_total",
    closed,
    kind="theorem",
    doc="Compose all three entry paths, the ranked loop, and the starvation suffix for the entire extracted body of function 13.",
  )
}

///|
fn term_pre(
  term : @kernel.Thm,
  p : @kernel.Term,
  tac : @tactics.Tactic,
) -> @kernel.Thm raise {
  let args = @basics.strip_comb(@kernel.concl(term)).1.to_array()
  let rule = @bool.ispecl(
    @list.List(args[:4].to_owned() + [p] + args[4:].to_owned()),
    thm("sl_term_pre"),
  )
  let hyp = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0).0
  @bool.mp(
    rule,
    @bool.conj(
      @tactics.prove(hyp, seq([tac, @logic.show_goal("term_pre")])),
      term,
    ),
  )
}

///|
fn prove_source_raw_inner(code : @kernel.Term) -> Fragment raise {
  active_code.val = Some(code)
  defer {
    active_code.val = None
  }
  member_header().then_(member_loop()).then_(member_trailer())
}

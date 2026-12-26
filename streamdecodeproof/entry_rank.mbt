// Specialize the entry-cover theorem to the concrete decoder family.
// raw_body has a single entry path: clear counters, store EOF, read phase.

///|
fn sd_ranked_entry() -> Unit raise {
  let sa = @logic.sassn
  let chunk = "take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))"
  let family = @kernel.vsubst(
    @list.List([(tm(chunk), tm("(chunk : \{bs})"))]),
    tm("sd_family(\{sd_family_params().join(",")})"),
  )
  let bridge = thm("sd_active_from_invariant")
  let (context, outer) = @basics.strip_forall(
    @basics.dest_imp(@kernel.concl(bridge)).0,
  )
  let (ready, exists) = @basics.dest_imp(outer)
  let (variable, goal) = @basics.dest_exists(exists)
  let (progress, entry) = @basics.dest_conj(
    @kernel.vsubst(@list.List([(family, variable)]), goal),
  )
  let cases = parts(@basics.dest_forall(entry).1)[1]
  let cover = @kernel.inst_rule(
    @list.List([
      (parts(cases)[0], tm("(ret : \{sa})")),
      (parts(cases)[1], tm("(target : \{sa})")),
    ]),
    @bool.spec_all(thm("sd_entry_cover")),
  )
  let premises = @basics.dest_imp(@kernel.concl(cover)).0
  let hit = @basics.dest_conj(premises).1
  let after = parts(hit)[0]
  let words = @basics.dest_list(parts(after)[1])
    .to_array()
    .map(x => @kernel.rand(@kernel.rand(x)))
  let locals = sd_dispatch_locals()
  assert_eq(words.length(), locals.length() + 8)
  let buf = tm("sd_write(\{sd_cleared(sd_state)},20,\{word("eof")})")
  let sub = [(buf, tm(sd_xs)), (tm(chunk), tm("(chunk : \{bs})"))] +
    locals.mapi((i, name) => (words[i + 8], tm(word(name))))
  let rank = @kernel.inst_rule(
    @list.List(sub),
    @bool.spec_all(thm("sd_entry_rank")),
  )
  let ready_proof = @kernel.assume_rule(ready)
  let assumptions = sd_fields(ready_proof)
  let started = sd_apply(
    at("sd_started_resume", [sd_state, "(v : StreamDecState)", word("eof")]),
    assumptions,
  )
  assert_true(
    @basics.aconv(@basics.dest_imp(@kernel.concl(rank)).0, @kernel.concl(started)),
    msg="raw entry state",
  )
  let inside = @bool.mp(rank, started)
  let needed = parts(@kernel.concl(inside))[0]
  let shuffle = @tactics.prove(
    @basics.list_mk_icomb("sd_entails", @list.List([after, needed])),
    seq([
      rw([thm("sd_entails"), thm("st")]),
      @logic.beta_goal(),
      rw([thm("star_pure_r"), @equal.gsym(thm("star_assoc"))]),
      rw(sd_stars() + [@class.thm("ETA_AX")]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([]),
    ]),
  )
  let transfer = @tactics.prove(
    @bool.mk_imp(
      @kernel.concl(shuffle),
      @bool.mk_imp(@kernel.concl(inside), hit),
    ),
    seq([
      rw([thm("sd_entails")]),
      @tactics.disch_tac,
      @tactics.disch_tac,
      gen,
      @tactics.disch_tac,
      @tactics.first_assum(u => @tactics.match_mp_tac(u)),
      @tactics.first_assum(u => @tactics.match_mp_tac(u)),
      @tactics.first_assum(u => @tactics.accept_tac(u)),
    ]),
  )
  let proven = @bool.mp(@bool.mp(transfer, shuffle), inside)
  let initial = sd_accept(cover, [ready_proof, proven])
  assert_true(@basics.aconv(@kernel.concl(initial), entry))
  let under = @bool.list_mk_forall(context, @bool.mk_imp(ready, progress))
  let induction = @bool.mp(@bool.specl(context, @kernel.assume_rule(under)), ready_proof)
  let witness = @bool.exists_rule(
    exists,
    family,
    @bool.conj(induction, initial),
  )
  let whole = @bool.genl(context, @bool.disch(ready, witness))
  let result = @bool.disch(under, @bool.mp(bridge, whole))
  assert_true(@kernel.hyp(result).is_empty())
  assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
  @logic.record(
    "sd_active_from_dispatch",
    result,
    kind="theorem",
    doc="Instantiate raw_body's native induction with the concrete decoder family.",
  )
}

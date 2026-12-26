// Derive the invariant obligation directly from raw_body's modular contract
// and sd_ranked_body_total. This keeps raw_body (function 17) completely
// independent of the 5-buffer outer framing ABI.

///|
fn sd_raw_goal_term() -> @kernel.Term raise {
  let args = sd_raw_contract_terms().join(",")
  let pre = @logic.body_pre("sd_raw_pre(\{args})", "args", sd_raw_proto().zeros())
  let post = @logic.body_post("sd_raw_post(\{args})")
  let limit = "3*(8*val(\{word("n")})+7+val(\{word("cap")}))+2"
  let body = @basics.dest_imp(
      @basics.strip_forall(@kernel.concl(thm("sd_ranked_body_total"))).1,
    ).1
  let total = @basics.dest_imp(body).1
  let cost = @kernel.vsubst(
    @list.List([(tm(limit), tm("(limit : Num)"))]),
    parts(total)[9],
  )
  let body_total = @basics.list_mk_icomb(
    "sl_total_g",
    @list.List([
      tm("sd_spec(\{inst})"),
      tm("(fs : List[Cl])"),
      tm("(tabs : List[(Tab_t,List[V_ref])])"),
      tm(inst),
      tm(post),
      tm(pre),
      tm("sd_raw_body_code"),
      tm(post),
      tm("[\{post}]"),
      cost,
    ]),
  )
  let vars = mod_vars +
    sd_raw_contract_vars().map(v => "∀ \{v}, ").join("") +
    "∀ args : List[Value], "
  tm(vars + "\{native_fact} → " + @term_syntax.print_term(body_total))
}

///|
fn sd_ranked_call() -> Unit raise {
  sd_raw_contract_defs()
  let goal = sd_raw_goal_term()
  let (vars, imp) = @basics.strip_forall(goal)
  let (nat, target) = @basics.dest_imp(imp)
  let fields = parts(target)
  let limit = tm("3*(8*val(\{word("n")})+7+val(\{word("cap")}))+2")
  let rank = tm("(ranked : \{family_ty})")
  let total = @kernel.inst_rule(
    @list.List([
      (fields[4], tm("(ret : \{@logic.sassn})")),
      (limit, tm("(limit : Num)")),
      (fields[2], tm("(tabs : List[(Tab_t,List[V_ref])])")),
    ]),
    @bool.spec_all(thm("sd_ranked_body_total")),
  )
  let first = @bool.mp(total, @kernel.assume_rule(nat))
  let (progress, body) = @basics.dest_imp(@kernel.concl(first))
  let ready = tm(sd_raw_ready)
  let start = @basics.list_mk_icomb(
    "sd_entails",
    @list.List([fields[5], parts(body)[5]]),
  )
  let item = @bool.mk_conj(progress, @bool.mk_forall(tm("(args : List[Value])"), start))
  let witness = @bool.mk_exists(rank, item)
  let ctx = @list.List(sd_raw_contract_terms().map(tm))
  let needed = @bool.list_mk_forall(ctx, @bool.mk_imp(ready, witness))
  let choose = @bool.mp(@bool.specl(ctx, @kernel.assume_rule(needed)), @kernel.assume_rule(ready))
  let (pass, entry) = @bool.conj_pair(@kernel.assume_rule(item))
  let full = sd_with_pre(
    @bool.mp(first, pass),
    @bool.spec(tm("(args : List[Value])"), entry),
  )
  let done = @logic.total_g(full.safe, full.term)
  let under_ready = @bool.choose_rule(rank, choose, done)
  // Discharge ready by pulling it out of sd_raw_pre via sl_pure_g / sd_term_pure!
  let (safe_u, term_u) = @bool.conj_pair(
    @simp.pure_once_rewrite_rule(ths([thm("sl_total_g")]))(under_ready),
  )
  let pure_pre = tm(
    "\{state_lambda} (\{sd_raw_ready}) && (\{@term_syntax.print_term(fields[5])})(vs,lc,gs,ms,h)",
  )
  let pre_ok = @tactics.prove(
    tm(
      "\{state_all}(\{@term_syntax.print_term(fields[5])})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(pure_pre)})(vs,lc,gs,ms,h)",
    ),
    seq([@logic.beta_goal(), rw([thm("sd_raw_pre")]), @logic.beta_goal(), strip, arw([])]),
  )
  let safe_pure = @bool.mp(
    @bool.ispecl(
      @list.List(
        fields[:5].to_owned() + [ready, fields[5], fields[6], fields[7], fields[8]],
      ),
      thm("sl_pure_g"),
    ),
    @bool.disch(ready, safe_u),
  )
  let safe_clean = @bool.mp(
    @bool.ispecl(
      @list.List(
        fields[:5].to_owned() + [pure_pre, fields[5], fields[6], fields[7], fields[8]],
      ),
      thm("sl_pre_g"),
    ),
    @bool.conj(pre_ok, safe_pure),
  )
  let term_pure = @bool.mp(
    @bool.ispecl(
      @list.List(
        fields[1:4].to_owned() + [ready, fields[5], fields[6], fields[9]],
      ),
      thm("sd_term_pure"),
    ),
    @bool.disch(ready, term_u),
  )
  let term_clean = @bool.mp(
    @bool.ispecl(
      @list.List(
        fields[1:4].to_owned() + [pure_pre, fields[5], fields[6], fields[9]],
      ),
      thm("sl_term_pre"),
    ),
    @bool.conj(pre_ok, term_pure),
  )
  let total_clean = @logic.total_g(safe_clean, term_clean)
  let derived = @bool.disch(
    needed,
    @bool.genl(vars, @bool.disch(nat, total_clean)),
  )
  assert_true(@kernel.hyp(derived).is_empty())
  assert_true(@kernel.frees(@kernel.concl(derived)).is_empty())
  @logic.record(
    "sd_active_from_invariant",
    derived,
    kind="theorem",
    doc="For raw_body (function 17), it suffices to establish the ranked path invariant and the single entry entailment.",
  )
}

// Derive the invariant obligation directly from the live-state ABI and
// the existing native-call rule. This keeps the two memory assertions,
// including the caller's outside heap, identical to the ones used by the
// forwarding proof. The quantifiers over registers are inside sd_call.

///|
fn sd_ranked_call() -> Unit raise {
  let active = tm("sd_active(sd_rep)")
  let expansion = @simp.pure_rewrite_conv(
    ths([thm("sd_active"), thm("sd_call")]),
  )(active)
  let (context, goal) = @basics.strip_forall(
    @equal.rhs(@kernel.concl(expansion)),
  )
  let (live, call) = @basics.dest_imp(goal)
  let (env, execute) = @basics.strip_forall(call)
  let (ready, run) = @basics.dest_imp(execute)
  let result = parts(@basics.dest_exists(run).1)[9]
  let inputs = sd_fields(@kernel.assume_rule(ready))
  let image = inputs.filter(t => {
      @logic.head_name(@kernel.concl(t)) == "region_image"
    })[0]
  let initial = parts(@kernel.concl(image))[0]
  let native = @kernel.inst_rule(
    @list.List([
      (initial, tm("(initial : \{regions})")),
      (result, tm("(result : \{sd_rel})")),
      (tm("sd_spec(\{inst})"), tm("(G : \{@logic.specs_ty})")),
    ]),
    @bool.spec_all(thm("sd_step_from_native")),
  )
  let required = @basics.conjuncts(@basics.dest_imp(@kernel.concl(native)).0).to_array()
  let (args, t) = @basics.dest_forall(required[1])
  let fields = parts(t)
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
  let first = @bool.mp(total, inputs[0])
  let (progress, body) = @basics.dest_imp(@kernel.concl(first))
  let start = @bool.mk_forall(
    args,
    @basics.list_mk_icomb("sd_entails", @list.List([fields[5], parts(body)[5]])),
  )
  let item = @bool.mk_conj(progress, start)
  let witness = @bool.mk_exists(rank, item)
  let needed = @bool.list_mk_forall(
    context,
    @bool.mk_imp(live, @bool.list_mk_forall(env, @bool.mk_imp(ready, witness))),
  )
  let at_call = @bool.specl(context, @kernel.assume_rule(needed))
  let under = @bool.specl(env, @bool.mp(at_call, @kernel.assume_rule(live)))
  let choose = @bool.mp(under, @kernel.assume_rule(ready))
  let (pass, entry) = @bool.conj_pair(@kernel.assume_rule(item))
  let full = sd_with_pre(@bool.mp(first, pass), @bool.spec(args, entry))
  let premise = @bool.gen(args, @logic.total_g(full.safe, full.term))
  let cost = @kernel.rand(@kernel.concl(full.term))
  let spec = @bool.mp(
    @bool.ispecl(@list.List(fields[1:4].to_owned()), thm("sd_module_specs")),
    inputs[0],
  )
  let forward = @kernel.inst_rule(@list.List([(cost, fields[9])]), native)
  let proof = sd_accept(
    forward,
    [spec, premise] + inputs[:6].to_owned() + [image],
  )
  let count = @kernel.rand(@kernel.concl(proof))
  let exists = @bool.choose_rule(
    rank,
    choose,
    @bool.exists_rule(run, count, proof),
  )
  let whole = @bool.genl(
    context,
    @bool.disch(live, @bool.genl(env, @bool.disch(ready, exists))),
  )
  let derived = @bool.disch(needed, @kernel.eq_mp(@equal.sym(expansion), whole))
  assert_true(@kernel.hyp(derived).is_empty())
  assert_true(@kernel.frees(@kernel.concl(derived)).is_empty())
  @logic.record(
    "sd_active_from_invariant",
    derived,
    kind="theorem",
    doc="For the supplied live state, it suffices to establish the ranked path invariant and the entry entailment. The initial rank is bounded by the input bits, reservoir, output space and subphase priority.",
  )
}

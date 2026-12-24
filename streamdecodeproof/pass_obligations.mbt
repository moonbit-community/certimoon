// Open the invariant at an arbitrary rank and concrete machine frame.
// Keep the remaining obligations pointwise. This removes the LCF stack
// and frame quantifiers from each individual decoder transition.

///|
fn sd_active_from_passes() -> Unit raise {
  let bridge = thm("sd_active_from_dispatch")
  let (ctx, outer) = @basics.strip_forall(
    @basics.dest_imp(@kernel.concl(bridge)).0,
  )
  let (live, call) = @basics.dest_imp(outer)
  let (env, inner) = @basics.strip_forall(call)
  let (ready, invariant) = @basics.dest_imp(inner)
  let rank = tm("(rank : Num)")
  let expand = @simp.pure_once_rewrite_conv(ths([thm("sd_pass_invariant")]))(
    invariant,
  )
  let (r, body) = @basics.dest_forall(@equal.rhs(@kernel.concl(expand)))
  let step = @kernel.vsubst(@list.List([(rank, r)]), body)
  let expose = @simp.pure_rewrite_conv(
    ths([thm("sd_entails"), thm("sd_family")]),
  )(step)
  let reveal = @kernel.trans(
    expose,
    sd_beta()(@equal.rhs(@kernel.concl(expose))),
  )
  let (stack, at_head) = @basics.strip_forall(@equal.rhs(@kernel.concl(reveal)))
  let (exists, goal) = @basics.dest_imp(at_head)
  let (locals, entry) = @basics.strip_exists(exists)
  guard @basics.is_conj(entry) else {
    raise Failure("unexpected point " + @logic.show(entry))
  }
  let (point, frame) = @bool.conj_pair(@kernel.assume_rule(entry))
  let args = sd_fields(@kernel.assume_rule(ready))
  let (opened, caller) = @bool.conj_pair(@kernel.assume_rule(live))
  let size = args.filter(t => {
      @basics.aconv(@kernel.concl(t), tm("(size : Num) == val(\{word("cap")})"))
    })[0]
  let post = @simp.pure_rewrite_rule(ths([size]))(caller)
  let slice = sd_from_fields(@bool.spec_all(thm("sd_dispatch_slice")), args)
  let start = @bool.mp(
    at("sd_live_header", [
      "sd_rep",
      sd_state,
      "(seed : \{bs})",
      "(v : StreamDecState)",
    ]),
    opened,
  )
  let point_data = @simp.pure_once_rewrite_rule(ths([thm("sd_point")]))(point)
  let room = sd_from_fields(
    @bool.spec_all(thm("sd_dispatch_room")),
    args + sd_fields(start) + sd_fields(point_data),
  )
  let jump = parts(parts(step)[1])[2]
  let law = @kernel.inst_rule(
    @list.List([(jump, tm("(jump : \{@logic.sassn})"))]),
    @bool.spec_all(thm("sd_dispatch_from_passes")),
  )
  let select = sd_from_fields(
    law,
    [post, point] + args + sd_fields(slice) + sd_fields(room),
  )
  let guards = @basics.dest_imp(@kernel.concl(select)).0
  let branches = @bool.list_mk_forall(
    locals,
    @bool.mk_imp(@kernel.concl(point), guards),
  )
  let pending = @bool.mk_forall(rank, branches)
  let branch = @bool.mp(
    @bool.specl(locals, @bool.spec(rank, @kernel.assume_rule(pending))),
    point,
  )
  let path = @bool.mp(select, branch)
  let entail = @simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(path)
  let actual = normal(@bool.specl(stack, entail))
  let selected = @bool.mp(actual, normal(frame))
  let normalized = sd_beta()(goal)
  let checked = @kernel.eq_mp(@equal.sym(normalized), selected)
  let mut lifted = checked
  let mut tail = entry
  for name in locals.to_array().rev() {
    tail = @bool.mk_exists(name, tail)
    lifted = @bool.choose_rule(name, @kernel.assume_rule(tail), lifted)
  }
  let entailed = @bool.genl(stack, @bool.disch(exists, lifted))
  let each = @kernel.eq_mp(@equal.sym(reveal), entailed)
  let inductive = @kernel.eq_mp(@equal.sym(expand), @bool.gen(rank, each))
  let need = @bool.list_mk_forall(
    ctx,
    @bool.mk_imp(live, @bool.list_mk_forall(env, @bool.mk_imp(ready, pending))),
  )
  let at_call = @bool.mp(
    @bool.specl(ctx, @kernel.assume_rule(need)),
    @kernel.assume_rule(live),
  )
  let premises = @bool.mp(@bool.specl(env, at_call), @kernel.assume_rule(ready))
  let result = @bool.prove_hyp(premises, inductive)
  let cover = @bool.genl(
    ctx,
    @bool.disch(live, @bool.genl(env, @bool.disch(ready, result))),
  )
  let proof = @bool.disch(need, @bool.mp(bridge, cover))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  @logic.record(
    "sd_active_from_passes",
    proof,
    kind="theorem",
    doc="The five continuing cases are sufficient at every concrete decoder point. Both terminal and output-pressure paths, stored starvation, entry and the ranked iteration are discharged.",
  )
}

///|
/// Inject a proved native path at its position in the dispatch choice.
fn sd_dispatch_path(
  target : @kernel.Term,
  selected : @kernel.Thm,
  index : Int32,
) -> @kernel.Thm raise {
  let intro = @tactics.prove(
    @bool.mk_imp(@kernel.concl(selected), target),
    seq([
      rw([thm("sd_entails"), thm("sd_dispatch_cases")]),
      @tactics.disch_tac,
      gen,
      @tactics.disch_tac,
      seq(Array::makei(index, _ => @tactics.disj2_tac)),
      // The final alternative is already a single path.
      @tactics.try_tac(@tactics.disj1_tac),
      @tactics.first_assum(t => @tactics.match_mp_tac(t)),
      @tactics.first_assum(t => @tactics.accept_tac(t)),
    ]),
  )
  @bool.mp(intro, selected)
}

///|
/// All three output cases decrease the rank by increasing the produced
/// prefix. Only the parser can take a back edge without writing bytes.
fn sd_active_from_parsing() -> Unit raise {
  let bridge = thm("sd_active_from_passes")
  let need = @basics.dest_imp(@kernel.concl(bridge)).0
  let (ctx, outer) = @basics.strip_forall(need)
  let (live, call) = @basics.dest_imp(outer)
  let (env, inner) = @basics.strip_forall(call)
  let (ready, step) = @basics.dest_imp(inner)
  let (locals, transition) = @basics.strip_forall(step)
  let (point, guards) = @basics.dest_imp(transition)
  let branches = @basics.conjuncts(guards).to_array()
  assert_eq(branches.length(), 5)
  let (start, _) = @bool.conj_pair(@kernel.assume_rule(live))
  let opened = @bool.mp(
    at("sd_live_header", [
      "sd_rep",
      sd_state,
      "(seed : \{bs})",
      "(v : StreamDecState)",
    ]),
    start,
  )
  let inputs = sd_fields(@kernel.assume_rule(ready))
  let spans = [sd_memory, "(outside : \{heap})", "(rest : \{regions})"] +
    sd_borrowed.map(x => word(x.0)) +
    sd_borrowed.map(x => "(\{x.1} : \{bs})")
  let limit = sd_fields(sd_apply(at("sd_borrowed_ranges", spans), inputs))
  let old = @kernel.assume_rule(point)
  let room = sd_fields(
    sd_apply(
      @bool.spec_all(thm("sd_dispatch_room")),
      inputs + sd_fields(opened) + sd_unfold("sd_point", old),
    ),
  )
  let facts = inputs + limit + room + [old] + sd_fields(opened)
  let nums = facts.filter(u => @logic.head_name(@kernel.concl(u)) == "<=")
  let proofs = ["stored_copy", "match_emit", "literal_emit"].mapi((i, path) => {
    let (guard_, target) = @basics.dest_imp(branches[i])
    let args = parts(parts(target)[1])
    let apply = normal(
      @kernel.inst_rule(
        @list.List([
          (args[0], tm("(ret : \{@logic.sassn})")),
          (args[1], tm("(after : \{@logic.sassn})")),
          (tm(sd_heap_frame), tm("(fp : \{rty})")),
        ]),
        @bool.spec_all(thm("sd_cover_" + path + "_pass")),
      ),
    )
    let chosen = sd_apply(
      apply,
      facts + sd_fields(@kernel.assume_rule(guard_)),
      solve=g => sd_arithmetic(nums, g),
    )
    @bool.disch(guard_, sd_dispatch_path(target, chosen, i + 5))
  })
  let generalize = (t : @kernel.Thm) => {
    @bool.genl(
      ctx,
      @bool.disch(
        live,
        @bool.genl(
          env,
          @bool.disch(ready, @bool.genl(locals, @bool.disch(point, t))),
        ),
      ),
    )
  }
  let pending = @bool.mk_conj(branches[3], branches[4])
  let rest = @bool.list_mk_forall(
    ctx,
    @bool.mk_imp(
      live,
      @bool.list_mk_forall(
        env,
        @bool.mk_imp(
          ready,
          @bool.list_mk_forall(locals, @bool.mk_imp(point, pending)),
        ),
      ),
    ),
  )
  let invoke = @bool.mp(
    @bool.specl(ctx, @kernel.assume_rule(rest)),
    @kernel.assume_rule(live),
  )
  let at_call = @bool.mp(@bool.specl(env, invoke), @kernel.assume_rule(ready))
  let parsed = @bool.mp(@bool.specl(locals, at_call), old)
  let checked = generalize(sd_pack(proofs + [parsed]))
  assert_true(@basics.aconv(need, @kernel.concl(checked)))
  let active = @bool.mp(bridge, checked)
  let reduced = @bool.disch(rest, active)
  sd_closed(
    "sd_active_from_parsing",
    @bool.mk_imp(rest, tm("sd_active(sd_rep)")),
    reduced,
  )
  let witness = @bool.exists_rule(
    @basics.dest_conj(expected_step()).1,
    tm("sd_rep"),
    active,
  )
  let total = @bool.conj(thm("sd_controls_total"), witness)
  sd_closed(
    "sd_step_from_parsing",
    @bool.mk_imp(rest, expected_step()),
    @bool.disch(rest, total),
  )
  let chunks = @bool.mp(thm("sd_chunk_from_step"), total)
  sd_closed(
    "sd_chunk_from_parsing",
    @bool.mk_imp(rest, @bool.mk_conj(expected_init(), expected_schedule())),
    @bool.disch(rest, chunks),
  )
}

///|
/// The final branch covers the block tag and the dynamic header reader.
fn sd_active_from_header() -> Unit raise {
  let bridge = thm("sd_active_from_parsing")
  let need = @basics.dest_imp(@kernel.concl(bridge)).0
  let (ctx, outer) = @basics.strip_forall(need)
  let (live, call) = @basics.dest_imp(outer)
  let (env, inner) = @basics.strip_forall(call)
  let (ready, step) = @basics.dest_imp(inner)
  let (locals, transition) = @basics.strip_forall(step)
  let (point, guards) = @basics.dest_imp(transition)
  let (token, header) = @basics.dest_conj(guards)
  let (guard_, target) = @basics.dest_imp(token)
  let old = @kernel.assume_rule(point)
  let inputs = sd_parse_premises(live, ready, old)
  let parsed = sd_token_cover(guard_, target, old, inputs)
  let rest = @bool.list_mk_forall(
    ctx,
    @bool.mk_imp(
      live,
      @bool.list_mk_forall(
        env,
        @bool.mk_imp(
          ready,
          @bool.list_mk_forall(locals, @bool.mk_imp(point, header)),
        ),
      ),
    ),
  )
  let invoke = @bool.mp(
    @bool.specl(ctx, @kernel.assume_rule(rest)),
    @kernel.assume_rule(live),
  )
  let at_call = @bool.mp(@bool.specl(env, invoke), @kernel.assume_rule(ready))
  let last = @bool.mp(@bool.specl(locals, at_call), old)
  let checked = @bool.genl(
    ctx,
    @bool.disch(
      live,
      @bool.genl(
        env,
        @bool.disch(
          ready,
          @bool.genl(locals, @bool.disch(point, @bool.conj(parsed, last))),
        ),
      ),
    ),
  )
  assert_true(@basics.aconv(need, @kernel.concl(checked)))
  let active = @bool.mp(bridge, checked)
  let reduced = @bool.disch(rest, active)
  sd_closed(
    "sd_active_from_header",
    @bool.mk_imp(rest, tm("sd_active(sd_rep)")),
    reduced,
  )
}

///|
/// The final dispatcher alternative covers all five header phases.
/// The two RLE entries share phase seven and distinguish the saved
/// symbol using the concrete payload at byte 104.
fn sd_header_total() -> Unit raise {
  let need = @basics.dest_imp(@kernel.concl(thm("sd_active_from_header"))).0
  let (ctx, outer) = @basics.strip_forall(need)
  let (live, call) = @basics.dest_imp(outer)
  let (env, inner) = @basics.strip_forall(call)
  let (ready, step) = @basics.dest_imp(inner)
  let (locals, transition) = @basics.strip_forall(step)
  let (point, branch_) = @basics.dest_imp(transition)
  let guard_ = @basics.dest_imp(branch_).0
  let modes = [2, 3, 5, 6, 7]
  let selected = sd_disjoin(@kernel.assume_rule(guard_), 0, (j, h) => {
    let cover = thm("sd_cover_" + sd_hdr_name(modes[j]))
    let invoke = @bool.mp(@bool.specl(ctx, cover), @kernel.assume_rule(live))
    let at_call = @bool.mp(@bool.specl(env, invoke), @kernel.assume_rule(ready))
    let here = @bool.mp(
      @bool.specl(locals, at_call),
      @kernel.assume_rule(point),
    )
    @bool.mp(here, h)
  })
  let pass = @bool.genl(
    locals,
    @bool.disch(point, @bool.disch(guard_, selected)),
  )
  let checked = @bool.genl(
    ctx,
    @bool.disch(live, @bool.genl(env, @bool.disch(ready, pass))),
  )
  sd_closed("sd_header_total", need, checked)
}

///|
/// The witness is the same concrete representation on entry, at every
/// back edge, and in the result of an arbitrary call.
fn sd_release_totals() -> Unit raise {
  let active = @bool.mp(thm("sd_active_from_header"), thm("sd_header_total"))
  sd_closed(
    "sd_active_sd_rep",
    tm("sd_active(sd_rep)"),
    active,
    doc="The concrete saved state represents the decoder across every active call. Stored copy, match copy, literal emission, token parsing and header parsing preserve the ranked loop invariant.",
  )
  let witness = @bool.exists_rule(
    @basics.dest_conj(expected_step()).1,
    tm("sd_rep"),
    active,
  )
  let total = @bool.conj(thm("sd_controls_total"), witness)
  sd_closed(
    "inflate_step_total",
    expected_step(),
    total,
    doc="The step export terminates on control and active paths. The same representation relates the saved state to the decoder at entry and return.",
  )
  let chunks = @bool.mp(thm("sd_chunk_from_step"), thm("inflate_step_total"))
  sd_closed(
    "stream_decode_chunk_invariance",
    @bool.mk_conj(expected_init(), expected_schedule()),
    chunks,
    doc="Initialization and the step contract establish the driver specification for every dictionary seed, input chunk list and legal schedule of positive output capacities.",
  )
}

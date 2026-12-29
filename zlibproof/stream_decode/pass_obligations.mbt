// Open the invariant at an arbitrary rank and concrete machine frame.
// Keep the remaining obligations pointwise. This removes the LCF stack
// and frame quantifiers from each individual raw_body transition.

///|
fn sd_active_from_passes() -> Unit raise {
  let bridge = thm("sd_active_from_dispatch")
  let (ctx, outer) = @basics.strip_forall(
    @basics.dest_imp(@kernel.concl(bridge)).0,
  )
  let (ready, invariant) = @basics.dest_imp(outer)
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
  let chunk = tm("take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))")
  let last = tm("val(\{word("eof")}) == 1")
  let chunk_eq = @kernel.refl(chunk)
  let last_eq = @kernel.refl(last)
  let slice = sd_from_fields(
    @kernel.inst_rule(
      @list.List([(chunk, tm("(chunk : \{bs})")), (last, tm("(last : Bool)"))]),
      @bool.spec_all(thm("sd_dispatch_slice")),
    ),
    args + [chunk_eq, last_eq],
  )
  let point_data = @simp.pure_once_rewrite_rule(ths([thm("sd_point")]))(point)
  let room = sd_from_fields(
    @bool.spec_all(thm("sd_dispatch_room")),
    args + sd_fields(point_data),
  )
  let jump = parts(parts(step)[1])[2]
  let law = @kernel.inst_rule(
    @list.List([(jump, tm("(jump : \{@logic.sassn})"))]),
    @bool.spec_all(thm("sd_dispatch_from_passes")),
  )
  let select = sd_from_fields(
    law,
    [point] + args + sd_fields(slice) + sd_fields(room),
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
  let need = @bool.list_mk_forall(ctx, @bool.mk_imp(ready, pending))
  let premises = @bool.mp(
    @bool.specl(ctx, @kernel.assume_rule(need)),
    @kernel.assume_rule(ready),
  )
  let result = @bool.prove_hyp(premises, inductive)
  let cover = @bool.genl(ctx, @bool.disch(ready, result))
  let proof = @bool.disch(need, @bool.mp(bridge, cover))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  @logic.record(
    "sd_active_from_passes",
    proof,
    kind="theorem",
    doc="The five continuing cases are sufficient at every concrete raw_body point.",
  )
}

///|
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
      @tactics.try_tac(@tactics.disj1_tac),
      @tactics.first_assum(t => @tactics.match_mp_tac(t)),
      @tactics.first_assum(t => @tactics.accept_tac(t)),
    ]),
  )
  @bool.mp(intro, selected)
}

///|
fn sd_active_from_parsing() -> Unit raise {
  let bridge = thm("sd_active_from_passes")
  let need = @basics.dest_imp(@kernel.concl(bridge)).0
  let (ctx, outer) = @basics.strip_forall(need)
  let (ready, step) = @basics.dest_imp(outer)
  let (locals, transition) = @basics.strip_forall(step)
  let (point, guards) = @basics.dest_imp(transition)
  let branches = @basics.conjuncts(guards).to_array()
  assert_eq(branches.length(), 5)
  let inputs = sd_fields(@kernel.assume_rule(ready))
  let chunk = tm("take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))")
  let chunk_eq = @kernel.refl(chunk)
  let old = @kernel.assume_rule(point)
  let room = sd_fields(
    sd_apply(
      @bool.spec_all(thm("sd_dispatch_room")),
      inputs + sd_unfold("sd_point", old),
    ),
  )
  let facts = inputs + room + [old, chunk_eq]
  let nums = facts.filter(u => @logic.head_name(@kernel.concl(u)) == "<=")
  let proofs = ["stored_copy", "match_emit", "literal_emit"].mapi((i, path) => {
    let (guard_, target) = @basics.dest_imp(branches[i])
    let args = parts(parts(target)[1])
    let apply = normal(
      @kernel.inst_rule(
        @list.List([
          (args[0], tm("(ret : \{@logic.sassn})")),
          (args[1], tm("(after : \{@logic.sassn})")),
          (chunk, tm("(chunk : \{bs})")),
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
      @bool.disch(ready, @bool.genl(locals, @bool.disch(point, t))),
    )
  }
  let pending = @bool.mk_conj(branches[3], branches[4])
  let rest = @bool.list_mk_forall(
    ctx,
    @bool.mk_imp(ready, @bool.list_mk_forall(locals, @bool.mk_imp(point, pending))),
  )
  let at_call = @bool.mp(
    @bool.specl(ctx, @kernel.assume_rule(rest)),
    @kernel.assume_rule(ready),
  )
  let parsed = @bool.mp(@bool.specl(locals, at_call), old)
  let checked = generalize(sd_pack(proofs + [parsed]))
  assert_true(@basics.aconv(need, @kernel.concl(checked)))
  let active = @bool.mp(bridge, checked)
  let reduced = @bool.disch(rest, active)
  sd_closed(
    "sd_active_from_parsing",
    @bool.mk_imp(rest, @kernel.concl(active)),
    reduced,
  )
}

///|
fn sd_active_from_header() -> Unit raise {
  let bridge = thm("sd_active_from_parsing")
  let need = @basics.dest_imp(@kernel.concl(bridge)).0
  let (ctx, outer) = @basics.strip_forall(need)
  let (ready, step) = @basics.dest_imp(outer)
  let (locals, transition) = @basics.strip_forall(step)
  let (point, guards) = @basics.dest_imp(transition)
  let (token, header) = @basics.dest_conj(guards)
  let (guard_, target) = @basics.dest_imp(token)
  let old = @kernel.assume_rule(point)
  let inputs = sd_parse_premises(ready, old)
  let parsed = sd_token_cover(guard_, target, old, inputs)
  let rest = @bool.list_mk_forall(
    ctx,
    @bool.mk_imp(ready, @bool.list_mk_forall(locals, @bool.mk_imp(point, header))),
  )
  let at_call = @bool.mp(
    @bool.specl(ctx, @kernel.assume_rule(rest)),
    @kernel.assume_rule(ready),
  )
  let last = @bool.mp(@bool.specl(locals, at_call), old)
  let checked = @bool.genl(
    ctx,
    @bool.disch(
      ready,
      @bool.genl(locals, @bool.disch(point, @bool.conj(parsed, last))),
    ),
  )
  assert_true(@basics.aconv(need, @kernel.concl(checked)))
  let active = @bool.mp(bridge, checked)
  let reduced = @bool.disch(rest, active)
  sd_closed(
    "sd_active_from_header",
    @bool.mk_imp(rest, @kernel.concl(active)),
    reduced,
  )
}

///|
fn sd_header_total() -> Unit raise {
  let need = @basics.dest_imp(@kernel.concl(thm("sd_active_from_header"))).0
  let (ctx, outer) = @basics.strip_forall(need)
  let (ready, step) = @basics.dest_imp(outer)
  let (locals, transition) = @basics.strip_forall(step)
  let (point, branch_) = @basics.dest_imp(transition)
  let guard_ = @basics.dest_imp(branch_).0
  let modes = [2, 3, 5, 6, 7]
  let selected = sd_disjoin(@kernel.assume_rule(guard_), 0, (j, h) => {
    let cover = thm("sd_cover_" + sd_hdr_name(modes[j]))
    let at_call = @bool.mp(
      @bool.specl(ctx, cover),
      @kernel.assume_rule(ready),
    )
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
  let checked = @bool.genl(ctx, @bool.disch(ready, pass))
  sd_closed("sd_header_total", need, checked)
}

///|
fn sd_raw_body_totals() -> Unit raise {
  let raw_total = @bool.mp(thm("sd_active_from_header"), thm("sd_header_total"))
  sd_closed(
    "sd_raw_body_total",
    @kernel.concl(raw_total),
    raw_total,
    doc="Complete native safety and termination contract for raw_body (function 17) across all three formats and window sizes.",
  )
}

// Remove the stop modes before asking for the continuing-step proofs.
// At a stop, dispatch has exactly the same return assertion as the
// surrounding native function, even when the suffix executes first.

///|
fn sd_select_passes() -> Unit raise {
  let stops = [
    "loop_done", "loop_failed", "pending_full", "stored_full", "stored_exhausted",
  ]
  let sample = normal(@bool.spec_all(thm("sd_cover_pending_full")))
  let (base, example) = @basics.dest_imp(@kernel.concl(sample))
  let pre = @bool.list_mk_conj(
    @list.List(@basics.conjuncts(base).to_array()[:5].to_owned()),
  )
  let facts = sd_fields(@kernel.assume_rule(pre))
  let before = parts(example)[0]
  let ret = parts(parts(example)[1])[0]
  let jump = parts(parts(example)[1])[2]
  let after = @basics.list_mk_icomb("sd_suffix_cases", @list.List([ret, ret]))
  let join = (name : String) => {
    let target = @basics.list_mk_icomb(name, @list.List([ret, after, jump]))
    @basics.list_mk_icomb("sd_entails", @list.List([before, target]))
  }
  let goal = join("sd_dispatch_cases")
  let chunk = tm("take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))")
  let modes = sd_from_fields(
    @kernel.inst_rule(
      @list.List([(chunk, tm("(chunk : \{bs})"))]),
      @bool.spec_all(thm("sd_dispatch_modes")),
    ),
    facts,
  )
  let passes = []
  let mut rest = @kernel.concl(modes)
  for _ in 0..<9 {
    let (branch_, more) = @basics.dest_disj(rest)
    passes.push(branch_)
    rest = more
  }
  passes.push(rest)
  let cases = passes.mapi((i, guard_) => {
    let under = @kernel.assume_rule(guard_)
    if i >= stops.length() {
      return @bool.mp(@kernel.assume_rule(@bool.mk_imp(guard_, goal)), under)
    }
    let name = stops[i]
    let stop = normal(
      @kernel.inst_rule(
        @list.List([(after, tm("(after : \{@logic.sassn})"))]),
        @bool.spec_all(thm("sd_cover_" + name)),
      ),
    )
    let inputs = facts + sd_fields(under)
    let selected = if i < 2 {
      let fixed = tm("\{word("r10")} == word(\{10+i})")
      let eq = @bool.mp(
        @tactics.prove(
          @bool.mk_imp(guard_, fixed),
          seq([
            rw([@equal.gsym(@words.thm("VAL_EQ"))]),
            @tactics.conv_tac(@words.word_reduce_conv),
            rw([]),
          ]),
        ),
        under,
      )
      let subst = ths([eq])
      let proof = sd_from_fields(
        stop,
        inputs.map(@simp.pure_rewrite_rule(subst)),
      )
      let replace = @simp.pure_rewrite_conv(subst)(join("sd_case_" + name))
      @kernel.eq_mp(@equal.sym(replace), proof)
    } else {
      sd_from_fields(stop, inputs)
    }
    let into_cases = @tactics.prove(
      @bool.mk_imp(@kernel.concl(selected), goal),
      seq([
        rw([thm("sd_entails"), thm("sd_dispatch_cases")]),
        @tactics.disch_tac,
        gen,
        @tactics.disch_tac,
        seq(Array::makei(i, _ => @tactics.disj2_tac)),
        @tactics.disj1_tac,
        @tactics.first_assum(u => @tactics.match_mp_tac(u)),
        @tactics.first_assum(u => @tactics.accept_tac(u)),
      ]),
    )
    @bool.mp(into_cases, selected)
  })
  let mut result = cases[9]
  for j in 0..<9 {
    let i = 8 - j
    rest = @bool.mk_disj(passes[i], rest)
    result = @bool.disj_cases(@kernel.assume_rule(rest), cases[i], result)
  }
  let discharged = @bool.prove_hyp(modes, result)
  let needed = @bool.list_mk_conj(
    @list.List(passes[5:].to_owned().map(guard_ => @bool.mk_imp(guard_, goal))),
  )
  let proof = sd_fields(@kernel.assume_rule(needed)).fold(init=discharged, (
    acc,
    u,
  ) => @bool.prove_hyp(u, acc))
  let general = @bool.gen_all(@bool.disch(pre, @bool.disch(needed, proof)))
  assert_true(@kernel.hyp(general).is_empty())
  @logic.record(
    "sd_dispatch_from_passes",
    general,
    kind="theorem",
    doc="Terminal phases, both output-full cases, and stored starvation are discharged. The five remaining implications are stored output, match, literal, token, and header dispatch.",
  )
}

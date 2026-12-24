// Specialize the general entry-cover theorem to the actual invariant
// family. Use the registers returned by the native proof, including
// scratch locals used only on the seeded branch.

///|
fn sd_ranked_entry() -> Unit raise {
  let sa = @logic.sassn
  let fp = tm("(fp : \{rty})")
  let data = "(data : \{bs})"
  let family = @kernel.vsubst(
    @list.List([(tm(sd_heap_frame), fp)]),
    tm("sd_family(\{sd_family_params().join(",")})"),
  )
  let bridge = thm("sd_active_from_invariant")
  let (context, outer) = @basics.strip_forall(
    @basics.dest_imp(@kernel.concl(bridge)).0,
  )
  let (live, call) = @basics.dest_imp(outer)
  let (env, inner) = @basics.strip_forall(call)
  let (ready, exists) = @basics.dest_imp(inner)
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
  let paths = @basics.conjuncts(premises).to_array()
  let opened = @bool.conjunct1(@kernel.assume_rule(live))
  let ready_proof = @kernel.assume_rule(ready)
  let step = (path : StartPath, branch : @kernel.Term) => {
    let (guard_, hit) = @basics.dest_imp(branch)
    let after = parts(hit)[0]
    let words = @basics.dest_list(parts(after)[1])
      .to_array()
      .map(x => @kernel.rand(@kernel.rand(x)))
    let locals = sd_dispatch_locals()
    assert_eq(words.length(), locals.length() + 10)
    let buf = @kernel.vsubst(
      @list.List([(tm(data), tm(sd_bulk_ys))]),
      tm(path.initial_bytes()),
    )
    let sub = [(buf, tm(sd_xs)), (tm(sd_heap_frame), fp)] +
      locals.mapi((i, name) => (words[i + 10], tm(word(name))))
    let rank = @kernel.inst_rule(
      @list.List(sub),
      @bool.spec_all(thm("sd_entry_rank")),
    )
    let image = at("sd_started_" + path.name() + "_image", [
      sd_state,
      "(seed : \{bs})",
      "(v : StreamDecState)",
      data,
      word("has"),
      word("eof"),
    ])
    let assumptions = [opened] +
      sd_fields(ready_proof) +
      sd_fields(@kernel.assume_rule(guard_))
    let inputs = @basics.conjuncts(@basics.dest_imp(@kernel.concl(image)).0).to_array()
    let pre = sd_pack(
      inputs.map(condition => {
        let matches = assumptions.filter(u => {
          @basics.aconv(condition, @kernel.concl(u))
        })
        guard !matches.is_empty() else {
          raise Failure("entry condition " + @logic.show(condition))
        }
        matches[0]
      }),
    )
    let started = @bool.mp(image, pre)
    assert_true(
      @basics.aconv(
        @basics.dest_imp(@kernel.concl(rank)).0,
        @kernel.concl(started),
      ),
      msg=path.name() + " state",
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
    @bool.disch(guard_, @bool.mp(@bool.mp(transfer, shuffle), inside))
  }
  let proven = [Existing, Empty, Seeded].mapi((j, path) => {
    step(path, paths[paths.length() - 3 + j]) catch {
      e => raise Failure("ranked entry " + path.name() + ": " + e.to_string())
    }
  })
  let initial = sd_accept(cover, [opened, ready_proof] + proven)
  assert_true(@basics.aconv(@kernel.concl(initial), entry))
  let under = @bool.list_mk_forall(
    context,
    @bool.mk_imp(live, @bool.list_mk_forall(env, @bool.mk_imp(ready, progress))),
  )
  let rule = @bool.mp(
    @bool.specl(context, @kernel.assume_rule(under)),
    @kernel.assume_rule(live),
  )
  let induction = @bool.mp(@bool.specl(env, rule), ready_proof)
  let witness = @bool.exists_rule(
    exists,
    family,
    @bool.conj(induction, initial),
  )
  let whole = @bool.genl(
    context,
    @bool.disch(live, @bool.genl(env, @bool.disch(ready, witness))),
  )
  let result = @bool.disch(under, @bool.mp(bridge, whole))
  assert_true(@kernel.hyp(result).is_empty())
  assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
  @logic.record(
    "sd_active_from_dispatch",
    result,
    kind="theorem",
    doc="Instantiate the native induction with the concrete decoder family. Initialization, reset, dictionary copy, the original frame and the initial rank are discharged on all three entry paths.",
  )
}

///|
/// Isolate the remaining dispatch obligation. In particular, the existential
/// in the step contract is witnessed by the same concrete representation
/// that was used to prove the three entries.
fn sd_dispatch_composition() -> Unit raise {
  let bridge = thm("sd_active_from_passes")
  let need = @basics.dest_imp(@kernel.concl(bridge)).0
  let active = @bool.mp(bridge, @kernel.assume_rule(need))
  let witness = @bool.exists_rule(
    @basics.dest_conj(expected_step()).1,
    tm("sd_rep"),
    active,
  )
  let step = @bool.conj(thm("sd_controls_total"), witness)
  let chunks = @bool.mp(thm("sd_chunk_from_step"), step)
  @logic.record(
    "sd_step_from_dispatch",
    @bool.disch(need, step),
    kind="theorem",
  )
  @logic.record(
    "sd_chunk_from_dispatch",
    @bool.disch(need, chunks),
    kind="theorem",
  )
}

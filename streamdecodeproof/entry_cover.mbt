// Instantiate the entry witnesses with the five borrowed buffers. The
// decoder checks the two slice lengths and may copy the dictionary.
// The source and destination payloads and both CRC regions stay framed.

///|
fn sd_cover_entries() -> Unit raise {
  let sa = @logic.sassn
  let ret = tm("(ret : \{sa})")
  let target = tm("(target : \{sa})")
  let obligation = @basics.dest_imp(
      @kernel.concl(thm("sd_active_from_invariant")),
    ).0
  let (live, call) = @basics.dest_imp(@basics.strip_forall(obligation).1)
  let (ready, witness) = @basics.dest_imp(@basics.strip_forall(call).1)
  let start = @basics.dest_conj(@basics.dest_exists(witness).1).1
  let (args, cover) = @basics.dest_forall(start)
  let cases = @basics.list_mk_icomb("sd_entry_cases", @list.List([ret, target]))
  let claim = @bool.mk_forall(
    args,
    @basics.list_mk_icomb("sd_entails", @list.List([parts(cover)[0], cases])),
  )
  let cells = sd_control_data(sd_state)
  let frame = region([2, 4, 8, 9].map(i => cells[i])).replace_all(
    old="(fp : \{rty})",
    new="(" + sd_heap_frame + ")",
  )
  let sub = @list.List([
    (tm(frame), tm("(fp : \{rty})")),
    (tm(sd_state), tm(sd_xs)),
    (tm("(data : \{bs})"), tm(sd_bulk_ys)),
    (tm(word(sd_in_size)), tm(word("sl"))),
    (tm(word(sd_out_size)), tm(word("dl"))),
  ])
  let subst = (t : @kernel.Term) => @kernel.vsubst(sub, t)
  let entry = (path : StartPath) => {
    let name = "entry_" + path.name()
    let raw = @basics.dest_imp(
        @basics.strip_forall(@kernel.concl(thm("sd_" + name + "_total"))).1,
      ).1
    let guard_ = subst(
      tm(path.guard_().replace_all(old=word("rphase"), new=sd_phase_word)),
    )
    let after = @equal.rhs(@kernel.concl(sd_beta()(subst(parts(raw)[7]))))
    let hit = @basics.list_mk_icomb("sd_entails", @list.List([after, target]))
    let rule = thm("sd_case_" + name)
    let pred = @basics.strip_abs(
        @equal.rhs(@basics.strip_forall(@kernel.concl(rule)).1),
      ).1
    let vars = @basics.strip_exists(pred).0
    let pick = match path {
      Empty => @tactics.disj1_tac
      Seeded => seq([@tactics.disj2_tac, @tactics.disj1_tac])
      Existing => seq([@tactics.disj2_tac, @tactics.disj2_tac])
    }
    let selected = seq([
      pick,
      rw([rule]),
      seq(vars.to_array().map(x => @tactics.exists_tac(subst(x)))),
      @logic.beta_goal(),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.conj_tac,
            @tactics.first(
              @list.List([
                @logic.solve(rw([thm("sd_entails")])),
                seq([
                  @tactics.first_assum(t => @tactics.match_mp_tac(t)),
                  arw([]),
                ]),
              ]),
            ),
          ]),
          seq([
            rw([thm("star_pure_r"), @equal.gsym(thm("star_assoc"))]),
            arw(sd_stars() + [@class.thm("ETA_AX")]),
          ]),
        ]),
      ),
    ])
    (@bool.mk_imp(guard_, hit), selected)
  }
  let existing = entry(Existing)
  let empty = entry(Empty)
  let seeded = entry(Seeded)
  let guard_ = @basics.dest_imp(existing.0).0
  let pre = @bool.list_mk_conj(
    @list.List([@basics.dest_conj(live).0, ready, existing.0, empty.0, seeded.0]),
  )
  let result = @bool.mk_imp(pre, claim)
  let live_args = ["sd_rep", sd_state, "(seed : \{bs})", "(v : StreamDecState)"]
  let spans = [sd_memory, "(outside : \{heap})", "(rest : \{regions})"] +
    sd_borrowed.map(x => word(x.0)) +
    sd_borrowed.map(x => "(\{x.1} : \{bs})")
  let gate = live_args +
    [word("p"), "(input : \{bs})", "(dst0 : \{bs})"] +
    ["i", "n", "off", "cap", "eof"].map(word)
  let unfold = [
      thm("sd_image_cells"),
      thm("region_cons"),
      @pair.thm("FST"),
      @pair.thm("SND"),
      @class.thm("ETA_AX"),
    ] +
    sd_stars()
  let _ = @logic.lemma_term(
    "sd_entry_cover",
    @bool.list_mk_forall(@kernel.frees(result), result),
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_active_gate", gate, arw([])),
      sd_fact("sd_borrowed_ranges", spans, arw([])),
      sd_fact("sd_live_header", live_args, arw([])),
      rw([thm("sd_entails"), thm("sd_entry_cases")]),
      gen,
      @tactics.disch_then(t => {
        @tactics.assume_tac(@simp.rewrite_rule(ths(unfold))(t))
      }),
      @logic.split_conjs(),
      @tactics.thenl(
        @class.asm_cases_tac(guard_),
        @list.List([
          existing.1,
          @tactics.thenl(
            @class.asm_cases_tac(tm("\{word("has")} == word(0)")),
            @list.List([empty.1, seeded.1]),
          ),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

// Cover raw_body's single straight-line entry path (sd_raw_entry_total).
// The source, destination, and arbitrary caller frame stay untouched.

///|
fn sd_cover_entries() -> Unit raise {
  let sa = @logic.sassn
  let ret = tm("(ret : \{sa})")
  let target = tm("(target : \{sa})")
  let obligation = @basics.dest_imp(
      @kernel.concl(thm("sd_active_from_invariant")),
    ).0
  let (ready, witness) = @basics.dest_imp(@basics.strip_forall(obligation).1)
  let start = @basics.dest_conj(@basics.dest_exists(witness).1).1
  let (args, cover) = @basics.dest_forall(start)
  let cases = @basics.list_mk_icomb("sd_entry_cases", @list.List([ret, target]))
  let claim = @bool.mk_forall(
    args,
    @basics.list_mk_icomb("sd_entails", @list.List([parts(cover)[0], cases])),
  )
  let cells = sd_raw_cells(sd_state, "(NIL : \{bs})")
  let frame = region(cells[1:].to_owned()).replace_all(
    old="(fp : \{rty})",
    new="(" + sd_raw_frame + ")",
  )
  let sub = @list.List([(tm(frame), tm("(fp : \{rty})")), (tm(sd_state), tm(sd_xs))])
  let subst = (t : @kernel.Term) => @kernel.vsubst(sub, t)
  let raw = @basics.dest_imp(
      @basics.strip_forall(@kernel.concl(thm("sd_raw_entry_total"))).1,
    ).1
  let after = @equal.rhs(@kernel.concl(sd_beta()(subst(parts(raw)[7]))))
  let hit = @basics.list_mk_icomb("sd_entails", @list.List([after, target]))
  let rule = thm("sd_case_raw_entry")
  let pred = @basics.strip_abs(
      @equal.rhs(@basics.strip_forall(@kernel.concl(rule)).1),
    ).1
  let vars = @basics.strip_exists(pred).0
  let pre = @bool.mk_conj(ready, hit)
  let result = @bool.mk_imp(pre, claim)
  let _ = @logic.lemma_term(
    "sd_entry_cover",
    @bool.list_mk_forall(@kernel.frees(result), result),
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      rw([thm("sd_entails"), thm("sd_entry_cases"), thm("sd_raw_pre")]),
      @logic.beta_goal(),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      rw([rule]),
      seq(vars.to_array().map(x => @tactics.exists_tac(subst(x)))),
      @tactics.conv_tac(sd_beta()),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.conj_tac,
            @tactics.first(
              @list.List([
                @logic.solve(seq([rw([thm("sd_entails")]), @tactics.conv_tac(sd_beta()), rw([])])),
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                seq([
                  @tactics.first_assum(t => @tactics.match_mp_tac(t)),
                  arw([]),
                ]),
              ]),
            ),
          ]),
          seq([
            rw([thm("st"), thm("sd_room")]),
            @logic.beta_goal(),
            arw(sd_stars() + [@lists.thm("APPEND"), @class.thm("ETA_AX")]),
            @tactics.repeat_tac(@tactics.conj_tac),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

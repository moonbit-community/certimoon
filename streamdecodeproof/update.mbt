// The public observation is for a whole call. Compose the updates made
// by individual passes without requiring either intermediate point to
// be an input or output boundary.

///|
fn sd_update_rules() -> Unit raise {
  let v = "(v : StreamDecState)"
  let t = "(t : StreamDecState)"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let args = "∀ v : StreamDecState, ∀ x : \{bs}, ∀ y : \{bs}, ∀ t : StreamDecState, "
  let env = "∀ q : Num, ∀ hold : Num, ∀ width : Num, ∀ credit : Num, "
  let point = "dec_next(v,x,y,q,hold,width,credit)"
  let next = "dec_next(v,x,y,dec_bits(t),dec_hold(t),dec_width(t),dec_credit(t))"
  let factor = "sd_factor(v,x,y,dec_resume(t))"
  let _ = lemma(
    "sd_next_factor",
    args + env + "dec_demand(v,x,y) && t == \{point} → \{factor}",
    seq([
      rw([thm("dec_demand"), thm("sd_factor")]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.subst_only("t"),
      gen,
      rw([thm("dec_next"), thm("dec_resume")]),
      @tactics.conv_tac(@equal.sym_conv),
      @tactics.match_mp_tac(thm("dec_lift_cut")),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_factor_next",
    args + "\{factor} → t == \{next}",
    seq([
      gen,
      @tactics.disch_tac,
      sd_fact(
        "sd_factor_resume",
        [
          v,
          x,
          y,
          "dec_resume(\{t})",
          "dec_bits(\{t})",
          "dec_hold(\{t})",
          "dec_width(\{t})",
          "dec_credit(\{t})",
        ],
        arw([]),
      ),
      @tactics.pop_assum(u => @tactics.mp_tac(u)),
      @tactics.struct_cases_tac(
        @bool.spec(tm(t), @ind_types.cases("streamDecState")),
      ),
      rw(
        [
          "dec_next", "dec_bits", "dec_hold", "dec_width", "dec_credit", "dec_resume",
        ].map(thm),
      ),
      @tactics.disch_tac,
      @tactics.ap_thm_tac,
      @tactics.ap_thm_tac,
      @tactics.ap_thm_tac,
      @tactics.ap_thm_tac,
      @tactics.ap_term_tac,
      rw([@class.thm("FUN_EQ_THM")]),
      gen,
      arw([]),
    ]),
  )
  let balance = "dec_width(t) < 8 && dec_hold(t) < EXP(2,dec_width(t)) && dec_bits(t)+dec_width(t) == dec_bits(v)+dec_width(v)+8*LENGTH(x) && LENGTH(y)+dec_credit(t) <= dec_credit(v)+2064*LENGTH(x)"
  let _ = lemma(
    "sd_update_factor",
    args + "dec_update(v,x,y,t) == (\{factor} && \{balance})",
    seq([
      rw([thm("dec_update")]),
      gen,
      @tactics.eq_tac,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
      ),
      @tactics.first(
        @list.List([
          @tactics.match_mp_tac(
            at("sd_next_factor", [
              v,
              x,
              y,
              t,
              "dec_bits(\{t})",
              "dec_hold(\{t})",
              "dec_width(\{t})",
              "dec_credit(\{t})",
            ]),
          ),
          @tactics.match_mp_tac(
            at("sd_factor_demand", [v, x, y, "dec_resume(\{t})"]),
          ),
          @tactics.match_mp_tac(thm("sd_factor_next")),
        ]),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first_assum(u => @tactics.accept_tac(u)),
    ]),
  )
  let _ = lemma(
    "sd_update_empty",
    "∀ v : StreamDecState, ∀ used : Num, dec_exact(v,used) → dec_update(v,NIL,NIL,v)",
    seq([
      rw([
        thm("dec_exact"),
        thm("sd_update_factor"),
        thm("sd_factor"),
        @lists.thm("APPEND"),
        @lists.thm("LENGTH"),
        thm("dec_lift_empty"),
        @arith.thm("ADD_CLAUSES"),
        @arith.thm("MULT_CLAUSES"),
        @arith.thm("LE_REFL"),
      ]),
      strip,
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_update_compose",
    args +
    "∀ a : \{bs}, ∀ b : \{bs}, ∀ u : StreamDecState, " +
    "dec_update(v,x,y,t) && dec_update(t,a,b,u) → dec_update(v,APPEND(x,a),APPEND(y,b),u)",
    seq([
      rw([
        thm("sd_update_factor"),
        thm("sd_factor"),
        @lists.thm("LENGTH_APPEND"),
      ]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            gen,
            rw([
              @equal.gsym(@lists.thm("APPEND_ASSOC")),
              @equal.gsym(@arith.thm("ADD_ASSOC")),
            ]),
            arw([thm("dec_lift_compose")]),
          ]),
          @int.asm_arith_tac,
        ]),
      ),
    ]),
    kind="theorem",
  )
}

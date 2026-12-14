// Loops with parameters (block type Tbf(i), whose type takes values from
// the stack), for g triples.
//
// A loop of type Tf(t1s, t2s) takes the top LENGTH(t1s) values, args, and
// steps to a label of that arity whose continuation is the loop itself:
// a br to it passes new args and starts the loop again. Compilers use
// such loops for loop-carried state (MoonBit's `for i = 0, c = ...; ...`
// loops `continue` with new values this way).
//
// - loop_p_base, loop_p_steps, loop_p_cases: what a configuration ending in
//   such a loop steps to (the loop's step, with exactly its args);
// - loop_p_step: that step;
// - sl_loop_p_g: the rule, with an invariant linv on the args (the stack
//   inside the loop) as well as the locals, globals, memory length and
//   heap; linv is the loop's precondition and its label's assertion, and
//   fixes the args' number;
// - sl_loop_p_st_g, sl_br_top_st_g: the forms sym_tac uses, from an exact
//   state.

///|
fn prove_loop_params() -> Unit raise {
  let sa = sassn
  let env = env_vars()
  let loop_e = "Basic(Loop((tb : Tb), (bs : List[B_e])))"
  let einstr_d = @ind_types.distinctness("einstr")
  let simple = @bool.gen_all(
    prove_arity(
      "arity_simple_loop_p",
      "reduce_simple",
      "∀ suf : List[Einstr], ∀ e2 : List[Einstr], reduce_simple(APPEND(suf, [\{loop_e}]), e2) && ALL(is_val, suf) → false",
      [thm("no_trap")],
    ),
  )
  let premise = (c : @equal.Conv) => @equal.rator_conv(
    @equal.rand_conv(@equal.rator_conv(@equal.rand_conv(c))),
  )
  let label_of = (args : String) => "[Label(LENGTH(\{args}), [\{loop_e}], APPEND(MAP(v_to_e, \{args}), MAP(Basic, bs)))]"
  // a base step of values then the loop: the loop's step, with all of them
  let base = lemma(
    "loop_p_base",
    "∀ s : Wstore, ∀ f : Wframe, ∀ suf : List[Einstr], ∀ tb : Tb, ∀ bs : List[B_e], ∀ s2 : Wstore, ∀ f2 : Wframe, ∀ e2 : List[Einstr], reduce_base(s, f, APPEND(suf, [\{loop_e}]), s2, f2, e2) && ALL(is_val, suf) → s2 == s && f2 == f && (∃ vcs : List[Value], ∃ u1s : List[Valtype], ∃ u2s : List[Valtype], suf == MAP(v_to_e, vcs) && tb_tf(f_inst(f), tb) == Tf(u1s, u2s) && LENGTH(vcs) == LENGTH(u1s) && e2 == \{label_of("vcs")})",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.conv_tac(
        premise(
          @equal.thenc(
            @simp.pure_once_rewrite_conv(
              ths([@wasm.thm("reduce_base_cases")]),
            ),
            arity_conv,
          ),
        ),
      ),
      @tactics.repeat_tac(@tactics.strip_tac),
      subst_vars(),
      @simp.asm_rewrite_tac(ths([])),
      @tactics.try_tac(@meson.asm_meson_tac(ths([simple]))),
    ]),
  )
  let map_app = lemma(
    "map_v_to_e_eq_append",
    "∀ ws : List[Value], ∀ pre : List[Einstr], ∀ sfx : List[Einstr], MAP(v_to_e, ws) == APPEND(pre, sfx) → (∃ w1 : List[Value], ∃ w2 : List[Value], ws == APPEND(w1, w2) && pre == MAP(v_to_e, w1) && sfx == MAP(v_to_e, w2))",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([
          @simp.rewrite_tac(ths([@lists.thm("MAP")])),
          @tactics.repeat_tac(@tactics.strip_tac),
          @tactics.exists_tac(tm("(NIL : List[Value])")),
          @tactics.exists_tac(tm("(NIL : List[Value])")),
          @meson.asm_meson_tac(
            ths([
              @lists.thm("APPEND_EQ_NIL"),
              @lists.thm("MAP"),
              @lists.thm("APPEND"),
            ]),
          ),
        ]),
        seq([
          @tactics.gen_tac,
          @tactics.struct_cases_tac(
            @bool.ispec(tm("(pre : List[Einstr])"), @lists.thm("list_CASES")),
          ),
          @simp.rewrite_tac(
            ths([
              @lists.thm("MAP"),
              @lists.thm("APPEND"),
              @lists.thm("CONS_11"),
            ]),
          ),
          @tactics.repeat_tac(@tactics.strip_tac),
          // pre is NIL (all of ws is the suffix), or starts with ws's head
          // (the rest by induction)
          @meson.asm_meson_tac(ths([@lists.thm("APPEND"), @lists.thm("MAP")])),
        ]),
      ]),
    ),
  )
  // a step of values then the loop: the loop's step with its args on top
  let steps = lemma(
    "loop_p_steps",
    "∀ s : Wstore, ∀ f : Wframe, ∀ ws : List[Value], ∀ tb : Tb, ∀ bs : List[B_e], ∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], reduce(s, f, APPEND(MAP(v_to_e, ws), [\{loop_e}]), s2, f2, es2) → s2 == s && f2 == f && (∃ ws0 : List[Value], ∃ wa : List[Value], ∃ u1s : List[Valtype], ∃ u2s : List[Valtype], ws == APPEND(ws0, wa) && tb_tf(f_inst(f), tb) == Tf(u1s, u2s) && LENGTH(wa) == LENGTH(u1s) && es2 == APPEND(MAP(v_to_e, ws0), \{label_of("wa")}))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have(
        "∃ pre : List[Einstr], ∃ suf : List[Einstr], ∃ e' : List[Einstr], MAP(v_to_e, (ws : List[Value])) == APPEND(pre, suf) && (es2 : List[Einstr]) == APPEND(pre, e') && reduce_base((s : Wstore), (f : Wframe), APPEND(suf, [\{loop_e}]), (s2 : Wstore), (f2 : Wframe), e')",
        seq([
          @tactics.match_mp_tac(@wasm.thm("step_basic")),
          @simp.asm_rewrite_tac(
            ths([@wasm.thm("all_vals_map"), einstr_d, @equal.gsym(einstr_d)]),
          ),
        ]),
      ),
      @tactics.pop_assum(th => @tactics.strip_assume_tac(th)),
      have(
        "ALL(is_val, (suf : List[Einstr]))",
        seq([
          @tactics.mp_tac(
            @bool.ispec(tm("(ws : List[Value])"), @wasm.thm("all_vals_map")),
          ),
          @simp.asm_rewrite_tac(ths([@lists.thm("ALL_APPEND")])),
          @meson.meson_tac(ths([])),
        ]),
      ),
      forward2(base),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      subst_vars(),
      @tactics.first_x_assum(th => {
        @tactics.strip_assume_tac(@drule.match_mp(map_app)(th))
      }),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(ths([thm("map_v_to_e_inj")])),
      ),
      subst_vars(),
      @simp.rewrite_tac(ths([])),
      @meson.asm_meson_tac(ths([])),
    ]),
  )
  // the same, for a stack whose top values have the loop's arity
  let code = "APPEND(MAP(v_to_e, (vs0 : List[Value])), APPEND(MAP(v_to_e, (args : List[Value])), [\{loop_e}]))"
  let entered = "APPEND(MAP(v_to_e, vs0), \{label_of("args")})"
  let cases = lemma(
    "loop_p_cases",
    "∀ s : Wstore, ∀ f : Wframe, ∀ vs0 : List[Value], ∀ args : List[Value], ∀ tb : Tb, ∀ bs : List[B_e], ∀ t1s : List[Valtype], ∀ t2s : List[Valtype], ∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], tb_tf(f_inst(f), tb) == Tf(t1s, t2s) && LENGTH(args) == LENGTH(t1s) && reduce(s, f, \{code}, s2, f2, es2) → s2 == s && f2 == f && es2 == \{entered}",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.first_x_assum(th => {
        @tactics.mp_tac(
          @drule.match_mp(steps)(
            @simp.rewrite_rule(
              ths([
                @lists.thm("APPEND_ASSOC"),
                @equal.gsym(@lists.thm("MAP_APPEND")),
              ]),
            )(th),
          ),
        )
      }),
      @tactics.repeat_tac(@tactics.strip_tac),
      have(
        "(u1s : List[Valtype]) == t1s",
        @meson.asm_meson_tac(ths([@ind_types.injectivity("tf")])),
      ),
      have(
        "(vs0 : List[Value]) == ws0 && (args : List[Value]) == wa",
        seq([
          @tactics.match_mp_tac(thm("append_len_eq")),
          @simp.asm_rewrite_tac(ths([])),
        ]),
      ),
      @tactics.pop_assum(th => @tactics.strip_assume_tac(th)),
      subst_vars(),
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
  let rb = @bool.conjuncts_rule(@wasm.thm("reduce_base_rules")).to_array()
  let step = lemma(
    "loop_p_step",
    "∀ s : Wstore, ∀ f : Wframe, ∀ vs0 : List[Value], ∀ args : List[Value], ∀ tb : Tb, ∀ bs : List[B_e], ∀ t1s : List[Valtype], ∀ t2s : List[Valtype], tb_tf(f_inst(f), tb) == Tf(t1s, t2s) && LENGTH(args) == LENGTH(t1s) → reduce(s, f, \{code}, s, f, \{entered})",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have(
        "reduce_base((s : Wstore), (f : Wframe), APPEND(MAP(v_to_e, (args : List[Value])), [\{loop_e}]), s, f, \{label_of("args")})",
        seq([
          @tactics.match_mp_tac(rb[37]),
          @meson.asm_meson_tac(ths([])),
        ]),
      ),
      @tactics.first_x_assum(th => {
        @tactics.mp_tac(@drule.match_mp(@wasm.thm("decomp_reduce"))(th))
      }),
      @tactics.disch_then(th => {
        @tactics.mp_tac(@bool.ispec(tm("LBase((vs0 : List[Value]), NIL)"), th))
      }),
      @simp.rewrite_tac(ths([@wasm.thm("lfill"), @lists.thm("APPEND_NIL")])),
    ]),
  )
  // the rule
  let lists = [
    @lists.thm("MAP"),
    @lists.thm("APPEND"),
    @lists.thm("APPEND_NIL"),
    @lists.thm("LENGTH"),
  ]
  let assoc = [
    @lists.thm("MAP_APPEND"),
    @equal.gsym(@lists.thm("APPEND_ASSOC")),
  ]
  let unassoc = [
    @lists.thm("APPEND_ASSOC"),
    @equal.gsym(@lists.thm("MAP_APPEND")),
  ]
  let pre = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (∃ args : List[Value], vs == APPEND(vs0, args) && linv(args, lc, gs, ms, h))"
  let post = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (∃ r : List[Value], vs == APPEND(vs0, r) && qb(r, lc, gs, ms, h))"
  let fr = "(fr : \{hprop})"
  let s_ = tm("(s : Wstore)")
  let f_ = tm("(f : Wframe)")
  let pre_facts = [thm("keep_in_mod")] + lift_facts()
  let linv = "(linv : \{sa})"
  let arity = "(∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, \{linv}(vs, lc, gs, ms, h) → LENGTH(vs) == LENGTH((t1s : List[Valtype])))"
  // linv of some heap: so its args have the loop's arity
  let args_arity = (v : String) => have(
    "LENGTH((\{v} : List[Value])) == LENGTH((t1s : List[Valtype]))",
    seq([
      @tactics.first_assum(th => {
        @tactics.strip_assume_tac(@drule.match_mp(thm("star_some"))(th))
      }),
      @meson.asm_meson_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "sl_loop_p_g",
    "\{env}∀ tb : Tb, ∀ bs : List[B_e], ∀ t1s : List[Valtype], ∀ t2s : List[Valtype], ∀ linv : \{sa}, ∀ qb : \{sa}, ∀ ls : List[\{sa}], ∀ vs0 : List[Value], tb_tf(inst, tb) == Tf(t1s, t2s) && \{arity} && \{triple_g("linv", "bs", "qb", "CONS(linv, ls)")} → \{triple_g(pre, "[Loop(tb, bs)]", post, "ls")}",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([thm("sl_triple_g")])),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.gen_tac,
      @tactics.x_gen_tac(tm(fr)),
      @tactics.repeat_tac(@tactics.gen_tac),
      // by induction on the steps left, for every state and stack
      @tactics.spec_tac(tm("(vs : List[Value])"), tm("(vs : List[Value])")),
      @tactics.spec_tac(f_, f_),
      @tactics.spec_tac(s_, s_),
      @tactics.spec_tac(tm("(n : Num)"), tm("(n : Num)")),
      @tactics.thenl(
        @nums.induct_tac,
        @list.List([
          @simp.rewrite_tac(ths([thm("safer")])),
          seq([
            @tactics.repeat_tac(@tactics.gen_tac),
            g_pre_facts(),
            subst_vars(),
            @tactics.rule_assum_tac(@simp.rewrite_rule(ths(lists))),
            args_arity("args"),
            have(
              "tb_tf(f_inst((f : Wframe)), (tb : Tb)) == Tf((t1s : List[Valtype]), (t2s : List[Valtype]))",
              @meson.asm_meson_tac(ths([thm("in_mod")])),
            ),
            @simp.rewrite_tac(ths(lists + assoc)),
            @simp.rewrite_tac(ths([thm("safer")])),
            specs_pred("n"),
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @meson.asm_meson_tac(ths([step])),
                seq([
                  @tactics.x_gen_tac(tm("(t1 : Wstore)")),
                  @tactics.x_gen_tac(tm("(t2 : Wframe)")),
                  @tactics.x_gen_tac(tm("(t3 : List[Einstr])")),
                  @tactics.disch_tac,
                  have(
                    "(t1 : Wstore) == s && (t2 : Wframe) == f && (t3 : List[Einstr]) == \{entered}",
                    seq([
                      @tactics.match_mp_tac(cases),
                      @meson.asm_meson_tac(ths([])),
                    ]),
                  ),
                  @tactics.pop_assum(th => @tactics.strip_assume_tac(th)),
                  subst_vars(),
                  @tactics.match_mp_tac(thm("safer_label")),
                  @tactics.exists_tac(
                    tm("keep(fs, tabs, inst, lift((qb : \{sa}), \{fr}))"),
                  ),
                  @tactics.exists_tac(tm("keep(fs, tabs, inst, lift(\{linv}, \{fr}))")),
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      // the body is safe from the invariant, on the args
                      seq([
                        @tactics.first_x_assum(th => {
                          @tactics.mp_tac(
                            @bool.ispecl(
                              @list.List([
                                tm("(n : Num)"),
                                tm(fr),
                                s_,
                                f_,
                                tm("(args : List[Value])"),
                              ]),
                              th,
                            ),
                          )
                        }),
                        @simp.rewrite_tac(ths(lists + pre_facts)),
                        @meson.asm_meson_tac(ths([])),
                      ]),
                      @tactics.thenl(
                        @tactics.conj_tac,
                        @list.List([
                          // the body's values leave the loop
                          seq([
                            @tactics.repeat_tac(@tactics.strip_tac),
                            keep_lift_mono("(qb : \{sa})", "(vs : List[Value])"),
                          ]),
                          // a br 0 passes new args: the loop again
                          seq([
                            @tactics.repeat_tac(@tactics.gen_tac),
                            @tactics.disch_tac,
                            @tactics.disch_then(th => {
                              @tactics.strip_assume_tac(
                                @simp.rewrite_rule(ths(pre_facts))(th),
                              )
                            }),
                            args_arity("vs"),
                            @tactics.thenl(
                              @tactics.conj_tac,
                              @list.List([
                                @simp.asm_rewrite_tac(ths([])),
                                seq([
                                  @tactics.match_mp_tac(thm("safer_down")),
                                  @tactics.exists_tac(tm("(n : Num)")),
                                  @tactics.thenl(
                                    @tactics.conj_tac,
                                    @list.List([
                                      @tactics.first_assum(th => @tactics.accept_tac(th)),
                                      seq([
                                        @simp.rewrite_tac(ths(unassoc)),
                                        @tactics.first_x_assum(th => {
                                          @tactics.match_mp_tac(th)
                                        }),
                                        @simp.rewrite_tac(ths(pre_facts)),
                                        @meson.asm_meson_tac(ths([])),
                                      ]),
                                    ]),
                                  ),
                                ]),
                              ]),
                            ),
                          ]),
                        ]),
                      ),
                    ]),
                  ),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  // from an exact state: its top values are the args
  let state = "st(APPEND((v : List[Value]), (args : List[Value])), (l : List[Value]), (R : \{rty}))"
  let after = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (r : \{sa})(APPEND(v, vs), lc, gs, ms, h)"
  let pre_v = pre.replace_all(old="vs0", new="(v : List[Value])")
  let post_v = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (∃ rv : List[Value], vs == APPEND((v : List[Value]), rv) && (r : \{sa})(APPEND(v, rv), lc, gs, ms, h))"
  let _ = lemma(
    "sl_loop_p_st_g",
    "\{env}∀ tb : Tb, ∀ t1s : List[Valtype], ∀ t2s : List[Valtype], tb_tf(inst, tb) == Tf(t1s, t2s) → (∀ linv : \{sa}, ∀ v : List[Value], ∀ args : List[Value], ∀ l : List[Value], ∀ R : \{rty}, ∀ bs : List[B_e], ∀ r : \{sa}, ∀ ls : List[\{sa}], \{arity} && (∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, R(gs, ms, h) → linv(args, l, gs, ms, h)) && \{triple_g("linv", "bs", after, "CONS(linv, ls)")} → \{triple_g(state, "[Loop(tb, bs)]", "r", "ls")})",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_tac,
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("sl_conseq_g")),
      @tactics.exists_tac(tm(pre_v)),
      @tactics.exists_tac(tm(post_v)),
      @tactics.exists_tac(tm("(ls : List[\{sa}])")),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(
            seq([
              @tactics.match_mp_tac(thm("sl_loop_p_g")),
              @tactics.exists_tac(tm("(t1s : List[Valtype])")),
              @tactics.exists_tac(tm("(t2s : List[Valtype])")),
              @simp.asm_rewrite_tac(ths([])),
            ]),
          ),
          solve(
            seq([
              @tactics.repeat_tac(@tactics.gen_tac),
              @simp.rewrite_tac(ths([thm("st")])),
              @tactics.repeat_tac(@tactics.strip_tac),
              subst_vars(),
              @simp.asm_rewrite_tac(ths([])),
              @tactics.try_tac(@meson.asm_meson_tac(ths([]))),
            ]),
          ),
        ]),
      ),
    ]),
  )
  // a br whose label takes the top values of an exact state
  let _ = lemma(
    "sl_br_top_st_g",
    "\{env}∀ v : List[Value], ∀ top : List[Value], ∀ l : List[Value], ∀ R : \{rty}, ∀ i : Num, ∀ r : \{sa}, ∀ ls : List[\{sa}], i < LENGTH(ls) && (∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, R(gs, ms, h) → EL(i, ls, top, l, gs, ms, h)) → \{triple_g("st(APPEND(v, top), l, R)", "[Br(i)]", "r", "ls")}",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("sl_br_st_g")),
      @simp.asm_rewrite_tac(ths([])),
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.exists_tac(tm("(v : List[Value])")),
      @tactics.exists_tac(tm("(top : List[Value])")),
      @meson.asm_meson_tac(ths([])),
    ]),
  )
}

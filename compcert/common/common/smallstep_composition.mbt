// CompCert v3.18, common/Smallstep.v, finite executions and composition
// of forward simulations. TC is HOL Light's transitive closure.

///|
// Specialize the induction principle to one transition system. The HOL
// relation quantifies over the step function and environment as well.
fn prove_smallstep_run_induction() -> Unit raise {
  let ctx = "∀ step : \{ss_transition}, ∀ ge : G, ∀ P : (S, List[Event], S) -> Bool, "
  let path = "∀ s : S, ∀ t : List[Event], ∀ u : S, "
  let cons = "∀ s : S, ∀ t : List[Event], ∀ u : S, ∀ t' : List[Event], ∀ v : S, "
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let fixed = lemma("smallstep_star_induct_fixed",
    (
      $|\{ctx}(∀ s : S, P(s, e0, s)) &&
      $|(\{cons}step(ge, s, t, u) && P(u, t', v) → P(s, eapp(t, t'), v)) →
      $|(\{path}smallstep_star(step, ge, s, t, u) → P(s, t, u))
    ),
    seq([
      gens, @tactics.strip_tac,
      g => {
        let pred = (
          $|(step' : \{ss_transition}) => (ge' : G) => (s : S) => (t : List[Event]) => (u : S) =>
          $|  step' == (step : \{ss_transition}) && ge' == (ge : G) → (P : (S, List[Event], S) -> Bool)(s, t, u)
        )
        @tactics.mp_tac(@bool.ispec(tm(pred), thm("smallstep_star_induct")))(g)
      },
      rw([]), @tactics.thenl(@tactics.ants_tac, @list.List([
        seq([strip(), subst_vars(), asm_rw([]), meson([])]),
        @tactics.disch_then(h => seq([
          @tactics.mp_tac(@bool.specl(@list.List([tm("(step : \{ss_transition})"), tm("(ge : G)")]), h)),
          rw([]),
        ])),
      ])),
    ]))
  let base = "(\{path}step(ge, s, t, u) → P(s, t, u))"
  let more = "(\{cons}step(ge, s, t, u) && smallstep_plus(step, ge, u, t', v) && P(u, t', v) → P(s, eapp(t, t'), v))"
  let invert = lemma("smallstep_star_induct_plus",
    (
      $|\{ctx}\{base} && \{more} →
      $|(\{path}smallstep_star(step, ge, s, t, u) →
      $|  (u == s && t == e0) || smallstep_plus(step, ge, s, t, u) && P(s, t, u))
    ),
    seq([
      gens, @tactics.strip_tac, @tactics.match_mp_tac(fixed),
      rw([]), strip(), subst_vars(), rw([thm("E0_right")]),
      meson([thm("smallstep_plus_one"), thm("smallstep_plus_append"), thm("smallstep_plus_star")]),
    ]))
  let _ = lemma("smallstep_plus_ind2",
    (
      $|\{ctx}\{base} && \{more} →
      $|(\{path}smallstep_plus(step, ge, s, t, u) → P(s, t, u))
    ),
    seq([
      gens, @tactics.disch_then(h => {
        let tail = @drule.match_mp(invert)(h)
        seq([
          @tactics.strip_assume_tac(h), gens, @simp.once_rewrite_tac(ths([thm("smallstep_plus_cases")])),
          @tactics.strip_tac, subst_vars(),
          @tactics.first_assum(path => @tactics.strip_assume_tac(@drule.match_mp(tail)(path))),
          subst_vars(), rw([thm("E0_right")]), meson([]),
        ])
      }),
    ]))
}

///|
// Apply a curried simulation diagram to a run and a matching state.
fn ss_apply_diagram(rule : @kernel.Thm) -> @tactics.Tactic {
  @tactics.first_assum(run => {
    let advance = @drule.match_mp(rule)(run)
    @tactics.first_assum(h => @tactics.strip_assume_tac(@drule.match_mp(advance)(h)))
  })
}

///|
fn prove_smallstep_sequences() -> Unit raise {
  let ctx = "∀ l1 : Semantics[S, G], " + fsim_context +
    "smallstep_fsim_properties(l1, l2, order, states) → "
  let run = (name : String, result : String) =>
    "(∀ s : S, ∀ t : List[Event], ∀ v : S, smallstep_\{name}(l1, s, t, v) → " +
    "(∀ i : I, ∀ u : T, states(i, s, u) → \{result}))"
  let progress = "(∃ j : I, ∃ w : T, smallstep_plus_run(l2, u, t, w) && states(j, v, w))"
  let stutter = (r : String) => "(∃ j : I, \{r}(j, i) && t == e0 && states(j, v, u))"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let star = thm("smallstep_star_run")
  let plus = thm("smallstep_plus_run")
  let props = thm("smallstep_fsim_properties")
  let advance = lemma("smallstep_fsim_simulation'",
    ctx + run("run", progress + " || " + stutter("order")),
    seq([
      gens, @tactics.disch_then(h => {
        let fields = @bool.conjuncts_rule(@simp.rewrite_rule(ths([props]))(h)).to_array()
        seq([
          strip(), ss_apply_diagram(@simp.rewrite_rule(ths([star, plus]))(fields[3])), rw([plus]),
          meson([thm("smallstep_star_inv")]),
        ])
      }),
    ]))
  let simulate = lemma("smallstep_simulation_plus",
    ctx + run("plus_run", progress + " || " + stutter("TC(order)")),
    seq([
      gens, @tactics.disch_then(h => {
        let step = @simp.rewrite_rule(ths([thm("smallstep_run"), plus]))(@drule.match_mp(advance)(h))
        seq([
          rw([plus]), @tactics.match_mp_tac(thm("smallstep_plus_ind2")),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([strip(), ss_apply_diagram(step), meson([@rstc.thm("TC_INC")])]),
            seq([
              gens, @tactics.disch_then(pre => {
                let first = @drule.match_mp(step)(@bool.conjunct1(pre))
                let ih = @bool.conjunct2(@bool.conjunct2(pre))
                seq([
                  gens, @tactics.disch_then(h => @tactics.strip_assume_tac(@drule.match_mp(first)(h))),
                  @tactics.first_assum(h => @tactics.strip_assume_tac(@drule.match_mp(ih)(h))),
                  subst_vars(), rw([thm("E0_left"), thm("E0_right")]),
                  meson([thm("smallstep_plus_append"), thm("smallstep_plus_star"),
                    @rstc.thm("TC_INC"), @rstc.thm("TC_TRANS")]),
                ])
              }),
            ]),
          ])),
        ])
      }),
    ]))
  let _ = lemma("smallstep_simulation_star",
    ctx + run("star_run", "(∃ j : I, ∃ w : T, smallstep_star_run(l2, u, t, w) && states(j, v, w))"),
    seq([
      gens, @tactics.disch_then(h => {
        let many = @simp.rewrite_rule(ths([plus]))(@drule.match_mp(simulate)(h))
        seq([
          rw([star]), gens, @tactics.disch_then(run =>
            @tactics.strip_assume_tac(@drule.match_mp(thm("smallstep_star_inv"))(run))),
          strip(), @tactics.try_tac(ss_apply_diagram(many)), subst_vars(),
          meson([thm("smallstep_star_refl"), thm("smallstep_plus_star")]),
        ])
      }),
    ]))
}

///|
// The second simulation's index is primary. If the middle language
// makes no step, only the first index decreases. If it makes several
// steps while the target stays put, the second decreases along TC.
fn prove_smallstep_composition() -> Unit raise {
  let langs = ss_languages + "∀ l3 : Semantics[U, K], "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let props = thm("smallstep_fsim_properties")
  let fields = (h : @kernel.Thm) => @bool.conjuncts_rule(@simp.rewrite_rule(ths([props]))(h)).to_array()
  let empty = @tactics.prove(tm("∀ l : Semantics[S, G], ∀ s : S, smallstep_star_run(l, s, e0, s)"),
    rw([thm("smallstep_star_run"), thm("smallstep_star_refl")]))
  let lex = thm("lex_ord_rules")
  let compose = lemma("smallstep_compose_fsim_properties",
    (
      $|\{langs}∀ order : \{fsim_order}, ∀ states : \{fsim_states},
      #|∀ order' : (J, J) -> Bool, ∀ states' : (J, T, U) -> Bool,
      #|smallstep_fsim_properties(l1, l2, order, states) →
      #|smallstep_fsim_properties(l2, l3, order', states') →
      #|smallstep_fsim_properties(l1, l3, lex_ord(TC(order'), order),
      #|  (idx : (J, I)) => (s : S) => (v : U) =>
      #|    ∃ u : T, states(SND(idx), s, u) && states'(FST(idx), u, v))
    ),
    seq([
      gens, @tactics.disch_then(p => @tactics.disch_then(q => {
        let a = fields(p)
        let b = fields(q)
        let first = @drule.match_mp(thm("smallstep_fsim_simulation'"))(p)
        let second = @drule.match_mp(thm("smallstep_simulation_plus"))(q)
        let well_founded = @simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(thm("wf_lex_ord"))
        seq([
          rw([props, @pair.thm("FORALL_PAIR_THM"), @pair.thm("EXISTS_PAIR_THM"), @pair.thm("FST"), @pair.thm("SND")]),
          @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
            seq([@tactics.match_mp_tac(well_founded), rw([@rstc.thm("WF_TC"), b[0], a[0]])]),
            meson([a[1], b[1]]),
            meson([a[2], b[2]]),
            seq([strip(), ss_apply_diagram(first), @tactics.try_tac(ss_apply_diagram(second)),
              subst_vars(), meson([lex, empty])]),
            rw([b[4], a[4]]),
          ])),
        ])
      })),
    ]))
  let _ = lemma("smallstep_compose_forward_simulations",
    langs + "smallstep_forward_simulation(l1, l2) → smallstep_forward_simulation(l2, l3) → smallstep_forward_simulation(l1, l3)",
    seq([
      gens,
      @tactics.disch_then(h => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("smallstep_forward_simulation")]))(h))),
      @tactics.disch_then(h => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("smallstep_forward_simulation")]))(h))),
      @tactics.pop_assum(q => @tactics.pop_assum(p => {
        let result = @drule.match_mp(@drule.match_mp(compose)(p))(q)
        @tactics.accept_tac(@drule.match_mp(thm("smallstep_forward_simulation_intro"))(result))
      })),
    ]))
}

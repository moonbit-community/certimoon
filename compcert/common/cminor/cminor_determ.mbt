// CompCert's backend/Cminor.v (v3.18), receptiveness and determinacy.
// cminor_step_receptive and cminor_step_trace_length name the two parts
// of Coq's receptiveness proof. The determinacy proof uses local HOL
// lemmas for the two case inversions in Coq (booleans and switch keys).
// The tactics for inversion and equalities follow Asm's determinacy proof.

///|
fn invert(name : String, constructors : Array[@kernel.Thm]) -> @tactics.Tactic {
  @tactics.disch_then(h => seq([
    @tactics.strip_assume_tac(
      @simp.rewrite_rule(@list.List(constructors))(
        @simp.once_rewrite_rule(@list.List([thm(name + "_cases")]))(h),
      ),
    ),
    subst_vars(),
  ]))
}

///|
fn align_equalities(constructors : Array[@kernel.Thm]) -> @tactics.Tactic {
  let align = @tactics.first_x_assum(h1 => @tactics.first_assum(h2 => {
    let (left1, right1) = @kernel.dest_eq(@kernel.concl(h1))
    let (left2, right2) = @kernel.dest_eq(@kernel.concl(h2))
    if !@basics.aconv(left1, left2) || @basics.aconv(right1, right2) {
      return @tactics.no_tac
    }
    seq([
      @tactics.strip_assume_tac(
        @simp.rewrite_rule(@list.List(constructors))(@kernel.trans(@equal.sym(h1), h2)),
      ),
      subst_vars(),
    ])
  }))
  @tactics.repeat_tac(align)
}

///|
fn compare_derivations(
  rule : @kernel.Thm,
  consume : (@kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic {
  @tactics.first_assum(h1 => {
    let other = @drule.match_mp(rule)(h1)
    @tactics.first_assum(h2 => {
      if @basics.aconv(@kernel.concl(h1), @kernel.concl(h2)) {
        return @tactics.no_tac
      }
      consume(@drule.match_mp(other)(h2))
    })
  })
}

///|
fn semantics_equations() -> Array[@kernel.Thm] {
  [
    "cminor_semantics", "smallstep_semantics", "smallstep_semantics_gen",
    "smallstep_run", "smallstep_step", "smallstep_globalenv",
    "smallstep_symbolenv", "smallstep_initial_state", "smallstep_final_state",
  ].map(thm)
}

///|
fn prove_cminor_receptive() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let step = "cminor_step(ge, s, t1, s1)"
  let quant =
    "∀ ge : Cminor_genv, ∀ s : Cminor_state, ∀ t1 : List[Event], ∀ s1 : Cminor_state, "
  let invert_step = @tactics.disch_then(h => seq([
    @tactics.assume_tac(h),
    @tactics.strip_assume_tac(
      @simp.once_rewrite_rule(@list.List([thm("cminor_step_cases")]))(h),
    ),
    subst_vars(),
  ]))
  let silent = @simp.rewrite_rule(@list.List([thm("e0")]))(thm("match_traces_e0"))
  let receptive = thm("external_call_receptive")
  let find_step = @meson.asm_meson_tac(@list.List([]))
  let rules = @bool.conjuncts_rule(thm("cminor_step_rules")).to_array()
  let alternatives : Array[@tactics.Tactic] = []
  for i, rule in rules {
    let accept = if i == 7 || i == 21 {
      seq([
        @tactics.disch_tac,
        @tactics.first_assum(call => @tactics.first_assum(matches =>
          @tactics.strip_assume_tac(
            @drule.match_mp(@drule.match_mp(receptive)(call))(matches),
          ),
        )),
        @meson.asm_meson_tac(@list.List([rule])),
      ])
    } else {
      seq([rw([silent]), @tactics.disch_then(h => @tactics.subst1_tac(h)), find_step])
    }
    alternatives.push(accept)
  }
  lemma(
    "cminor_step_receptive",
    quant + "∀ t2 : List[Event], \{step} → match_traces(genv_to_senv(ge), t1, t2) → " +
      "(∃ s2 : Cminor_state, cminor_step(ge, s, t2, s2))",
    seq([gens, @tactics.thenl(invert_step, @list.List(alternatives))]),
  )
  lemma(
    "cminor_step_trace_length",
    quant + "\{step} → LENGTH(t1) <= 1",
    seq([
      gens, invert("cminor_step", []),
      rw([@lists.thm("LENGTH"), @calc_num.num_reduce_conv(tm("0 <= 1"))]),
      @tactics.first_assum(h => @tactics.accept_tac(
        @drule.match_mp(thm("external_call_trace_length"))(h),
      )),
    ]),
  )
  lemma(
    "cminor_semantics_receptive",
    "∀ p : Cminor_program, smallstep_receptive(cminor_semantics(p))",
    seq([
      rw([thm("smallstep_receptive"), thm("smallstep_single_events")] + semantics_equations()),
      @meson.meson_tac(@list.List([thm("cminor_step_receptive"), thm("cminor_step_trace_length")])),
    ]),
  )
}

///|
fn prove_cminor_evaluation() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let params = "∀ ge : Cminor_genv, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, "
  let rule = "cminor_eval_expr(ge, sp, e, m, a, "
  let constructors = [
    @ind_types.distinctness("cminor_expr"), @ind_types.injectivity("cminor_expr"),
    @ind_types.injectivity("option"),
  ]
  let use_induction_hypothesis = @tactics.try_tac(@tactics.first_x_assum(ih =>
    @tactics.first_assum(eval => seq([
      @tactics.assume_tac(@drule.match_mp(ih)(eval)),
      subst_vars(),
    ])),
  ))
  lemma(
    "cminor_eval_expr_determ",
    params + "∀ a : Cminor_expr, ∀ v : Val, \{rule}v) → (∀ v' : Val, \{rule}v') → v' == v)",
    seq([
      @tactics.match_mp_tac(thm("cminor_eval_expr_induct")),
      @tactics.repeat_tac(@tactics.conj_tac), gens,
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.first_x_assum(h => {
        let (head, _) = @basics.strip_comb(@kernel.concl(h))
        if @kernel.dest_const(head).0 != "cminor_eval_expr" {
          return @tactics.no_tac
        }
        @tactics.strip_assume_tac(
          @simp.rewrite_rule(@list.List(constructors))(
            @simp.once_rewrite_rule(@list.List([thm("cminor_eval_expr_cases")]))(h),
          ),
        )
      }),
      subst_vars(),
      use_induction_hypothesis, use_induction_hypothesis,
      align_equalities(constructors),
      @simp.asm_rewrite_tac(@list.List([])),
    ]),
  )
  let list = "cminor_eval_exprlist(ge, sp, e, m, al, "
  let list_cases = [@ind_types.distinctness("list"), @ind_types.injectivity("list")]
  lemma(
    "cminor_eval_exprlist_determ",
    params + "∀ al : List[Cminor_expr], ∀ vl : List[Val], \{list}vl) → " +
      "(∀ vl' : List[Val], \{list}vl') → vl' == vl)",
    seq([
      @tactics.match_mp_tac(thm("cminor_eval_exprlist_induct")),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([gens, invert("cminor_eval_exprlist", list_cases), rw([])]),
        seq([
          gens, @tactics.strip_tac, gens,
          invert("cminor_eval_exprlist", list_cases),
          rw(list_cases),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            compare_derivations(thm("cminor_eval_expr_determ"), h => @tactics.accept_tac(h)),
            @tactics.first_assum(ih => @tactics.first_assum(eval =>
              @tactics.accept_tac(@drule.match_mp(ih)(eval)),
            )),
          ])),
        ]),
      ])),
    ]),
  )
}

///|
fn prove_cminor_determinate() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let val_cases = [@ind_types.distinctness("val"), @ind_types.injectivity("val")]
  let bool_determ = @tactics.prove(
    tm("∀ v : Val, ∀ b : Bool, ∀ b' : Bool, val_bool_of_val(v, b) → val_bool_of_val(v, b') → b' == b"),
    seq([gens, invert("val_bool_of_val", val_cases), invert("val_bool_of_val", val_cases), rw([])]),
  )
  let switch_determ = @tactics.prove(
    tm("∀ islong : Bool, ∀ v : Val, ∀ n : Int, ∀ n' : Int, switch_argument(islong, v, n) → switch_argument(islong, v, n') → n' == n"),
    seq([gens, invert("switch_argument", val_cases), invert("switch_argument", val_cases), rw([])]),
  )
  let constructors = [
    "cminor_state", "cminor_stmt", "cminor_cont", "fundef", "val", "option",
  ]
  let discrimination = constructors.map(@ind_types.distinctness)
  let injection = [
    "cminor_state", "cminor_stmt", "cminor_cont", "fundef", "val", "option",
  ].map(@ind_types.injectivity)
  let not_suc = @nums.thm("NOT_SUC")
  let state_cases = discrimination + injection + [@nums.thm("SUC_INJ"), not_suc, @equal.gsym(not_suc)]
  let align = align_equalities(injection + [@pair.thm("PAIR_EQ")])
  let same_result = rule => @tactics.try_tac(compare_derivations(rule, h => seq([
    @tactics.assume_tac(h), subst_vars(),
  ])))
  let step = invert("cminor_step", state_cases)
  let external_determ = thm("external_call_determ")
  let external = @tactics.thenl(@tactics.conj_tac, @list.List([
    compare_derivations(external_determ, h => @tactics.accept_tac(@bool.conjunct1(h))),
    @tactics.disch_then(eq => compare_derivations(external_determ, h => {
      let results = @bool.conjunct2(h)
      let antecedent = @basics.dest_imp(@kernel.concl(results)).0
      let same = if @basics.aconv(antecedent, @kernel.concl(eq)) { eq } else { @equal.sym(eq) }
      seq([@tactics.strip_assume_tac(@bool.mp(results, same)), subst_vars(), rw([])])
    })),
  ]))
  let same_expr = same_result(thm("cminor_eval_expr_determ"))
  let same_args = same_result(thm("cminor_eval_exprlist_determ"))
  let nil_matches = @bool.conjunct1(thm("match_traces_rules"))
  let initial = invert("cminor_initial_state", state_cases)
  let final_state = invert("cminor_final_state", state_cases)
  lemma(
    "cminor_semantics_determinate",
    "∀ p : Cminor_program, smallstep_determinate(cminor_semantics(p))",
    seq([
      gens, rw([
        thm("smallstep_determinate"), thm("smallstep_single_events"), thm("smallstep_nostep"),
      ] + semantics_equations()),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
        seq([
          gens, step, step,
          @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([thm("cminor_is_call_cont")]))),
          @tactics.try_tac(@tactics.first_assum(h => @tactics.contr_tac(h))),
          same_expr, same_expr, same_args, same_result(bool_determ), same_result(switch_determ),
          align, rw([nil_matches]), external,
        ]),
        seq([gens, @tactics.match_accept_tac(thm("cminor_step_trace_length"))]),
        seq([gens, initial, initial, align, rw([])]),
        seq([gens, final_state, gens, step]),
        seq([gens, final_state, final_state, align, rw([])]),
      ])),
    ]),
  )
}

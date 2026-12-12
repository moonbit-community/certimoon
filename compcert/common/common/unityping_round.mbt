// CompCert v3.18, common/Unityping.v, one sweep over the queue.
// See unityping.mbt for authorship and license.

///|
fn prove_unityping_solve_rec() -> Unit raise {
  let env = uni_env
  let te = uni_te
  let args = "∀ e : \{env}, ∀ ch : Bool, "
  let ctx = te + "∀ q : \{uni_queue}, " + args
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let pass = def("unityping_pass_accept", te + (
    $|∀ r : Res[(\{env}, Bool)], unityping_pass_accept(te, r) ==
    $|  (∃ e : \{env}, ∃ b : Bool, r == OK((e, b)) && unityping_satisf(te, e))
  ))
  let ok = lemma("unityping_pass_ok", te + args +
    "unityping_pass_accept(te, OK((e, ch))) == unityping_satisf(te, e)",
    seq([rw([pass] + uni_result_rules()), meson([])]))
  let chain = lemma("unityping_pass_bind", te + (
    $|∀ r : Res[(Bool, \{env})], ∀ f : (Bool, \{env}) -> Res[(\{env}, Bool)],
    $|unityping_pass_accept(te, bind2(r, f)) == (∃ b : Bool, ∃ e : \{env},
    #|  r == OK((b, e)) && unityping_pass_accept(te, f(b, e)))
  ), seq([
    gens, @tactics.struct_cases_tac(@simp.rewrite_rule(ths([@pair.thm("EXISTS_PAIR_THM")]))(
      @bool.ispec(tm("(r : Res[(Bool, \{env})])"), @ind_types.cases("res")))),
    rw([thm("bind2")] + uni_result_rules()),
    @tactics.try_tac(meson([])),
    rw([pass, @ind_types.distinctness("res")]),
  ]))
  let step = lemma("unityping_move_then", te + (
    $|∀ r : Res[(Bool, \{env})], ∀ p : Bool,
    $|(∃ b : Bool, ∃ e : \{env}, r == OK((b, e)) && unityping_satisf(te, e) && p) ==
    #|  (unityping_move_accept(te, r) && p)
  ), seq([rw([thm("unityping_move_accept")]), meson([])]))
  let spec = lemma("unityping_solve_rec_spec", ctx +
    "unityping_pass_accept(te, unityping_solve_rec(e, ch, q)) == (unityping_satisf(te, e) && unityping_agree(te, q))",
    seq([
      @tactics.gen_tac, @lists.list_induct_tac, gens,
      asm_rw([thm("unityping_solve_rec"), thm("unityping_agree_nil"), thm("unityping_agree_cons"),
        chain, step, thm("unityping_move_spec"), ok]),
      meson([]),
    ]))
  let expanded = @simp.rewrite_rule(ths([pass]))(spec)
  let pre = ctx + "∀ e' : \{env}, ∀ ch' : Bool, unityping_solve_rec(e, ch, q) == OK((e', ch')) → unityping_satisf(te, e') → "
  let _ = lemma("unityping_solve_rec_incr", pre + "unityping_satisf(te, e)", meson([expanded]))
  let _ = lemma("unityping_solve_rec_sound", pre + "unityping_agree(te, q)", meson([expanded]))
  let _ = lemma("unityping_solve_rec_complete", ctx + (
    #|unityping_satisf(te, e) → unityping_agree(te, q) →
    $|  (∃ e' : \{env}, ∃ b : Bool, unityping_solve_rec(e, ch, q) == OK((e', b)) && unityping_satisf(te, e'))
  ), meson([expanded]))
}

///|
// Invert the head move and apply the list induction hypothesis to the
// updated map and change flag.
fn uni_sweep_step(
  finish : (@kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic {
  @tactics.disch_then(h => {
    let inv = @simp.rewrite_rule(ths([]))(@drule.match_mp(thm("bind2_inversion"))(h))
    @tactics.choose_then(a => @tactics.choose_then(b => {
      let head = @bool.conjunct1(b)
      let rest = @bool.conjunct2(b)
      @tactics.first_assum(ih => finish(head, @drule.match_mp(ih)(rest)))
    })(a))(inv)
  })
}

///|
fn prove_unityping_progress() -> Unit raise {
  let env = uni_env
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = "∀ q : \{uni_queue}, ∀ e : \{env}, ∀ ch : Bool, ∀ e' : \{env}, "
  let size = thm("unityping_weight_typenv")
  let length = @lists.thm("LENGTH")
  let sweep = thm("unityping_solve_rec")
  let n = "unityping_weight_typenv"
  let bound = lemma("unityping_length_move", (
    $|∀ e : \{env}, ∀ x : Positive, ∀ y : Positive, ∀ e' : \{env}, ∀ ch : Bool,
    $|unityping_move(e, x, y) == OK((ch, e')) →
    $|\{n}(e') + (if ch { 1 } else { 0 }) <= SUC(\{n}(e))
  ), seq([
    gens, @tactics.disch_then(h => {
      let shape = @drule.match_mp(thm("unityping_move_shape"))(h)
      @tactics.thenl(@class.cond_cases_tac, @list.List([
        @tactics.pop_assum(ch => rw([size, @bool.mp(@bool.conjunct2(shape), ch)])),
        seq([@tactics.strip_assume_tac(@bool.conjunct1(shape)), asm_rw([size, length])]),
      ]))
    }), arith(),
  ]))
  let sum = @tactics.prove(tm((
    #|∀ x : Num, ∀ y : Num, ∀ z : Num, ∀ l : Num, ∀ ch : Bool, ∀ b : Bool, ∀ c : Bool,
    #|y + (if b { 1 } else { 0 }) <= SUC(x) →
    #|z + (if c && !(ch || b) { 1 } else { 0 }) <= y + l →
    #|z + (if c && !ch { 1 } else { 0 }) <= x + SUC(l)
  )), seq([
    rw([@class.thm("FORALL_BOOL_THM")]), @tactics.repeat_tac(@tactics.strip_tac), @int.asm_arith_tac,
  ]))
  let total = lemma("unityping_length_solve_rec", ctx + (
    $|∀ ch' : Bool, unityping_solve_rec(e, ch, q) == OK((e', ch')) →
    $|\{n}(e') + (if ch' && !ch { 1 } else { 0 }) <= \{n}(e) + LENGTH(q)
  ), seq([
    @tactics.thenl(@lists.list_induct_tac, @list.List([
      seq([gens, rw([sweep, length] + uni_result_rules()), strip(), subst_vars(), rw([@tactics.prove(tm("∀ b : Bool, !(b && !b)"), meson([]))]), arith()]),
      seq([gens, rw([sweep, length]), uni_sweep_step((head, ih) => {
        let one = @drule.match_mp(bound)(head)
        @tactics.accept_tac(inj_match(sum, [one, ih]))
      })]),
    ])),
  ]))
  let _ = lemma("unityping_round_decreases",
    "∀ e : \{env}, ∀ e' : \{env}, unityping_round(e) == OK((e', T)) → \{n}(e') < \{n}(e)",
    seq([
      gens, rw([thm("unityping_round")]),
      @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(total)(h))),
      rw([size, thm("unityping_te_equ"), length]), arith(),
    ]))
}

///|
fn prove_unityping_round() -> Unit raise {
  let env = uni_env
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let common = [thm("unityping_te_typ"), thm("unityping_te_equ"), thm("unityping_lookup")]
  let mk = thm("unityping_makeassign")
  let same = @tactics.prove(tm((
    $|∀ d : A, ∀ e : \{env}, ∀ e' : \{env}, unityping_te_typ(e') == unityping_te_typ(e) →
    #|  unityping_makeassign(d, e') == unityping_makeassign(d, e)
  )), seq([gens, @tactics.disch_tac, asm_rw([@class.thm("FUN_EQ_THM"), mk] + common)]))
  let no_change = @bool.spec(tm("(d : A)"), thm("unityping_move_false"))
  let stable = lemma("unityping_solve_rec_false", (
    $|∀ d : A, ∀ q : \{uni_queue}, ∀ e : \{env}, ∀ ch : Bool, ∀ e' : \{env},
    #|unityping_solve_rec(e, ch, q) == OK((e', F)) →
    #|  !ch && unityping_agree(unityping_makeassign(d, e), q)
  ), seq([
    @tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
      seq([gens, rw([thm("unityping_solve_rec"), thm("unityping_agree_nil")] + uni_result_rules()), meson([])]),
      seq([
        gens, rw([thm("unityping_solve_rec"), thm("unityping_agree_cons")]),
        uni_sweep_step((head, ih) => {
          let neg = @simp.rewrite_rule(ths([@class.thm("DE_MORGAN_THM")]))(@bool.conjunct1(ih))
          let fixed = @simp.rewrite_rule(ths([@bool.conjunct2(neg)]))(head)
          let info = @drule.match_mp(no_change)(fixed)
          let eq = @drule.match_mp(@bool.spec(tm("(d : A)"), same))(@bool.conjunct1(info))
          let tail = @simp.rewrite_rule(ths([eq]))(@bool.conjunct2(ih))
          rw([@bool.conjunct1(neg), @bool.conjunct2(info), tail])
        }),
      ]),
    ])),
  ]))
  let _ = lemma("unityping_round_spec", uni_te +
    "∀ e : \{env}, unityping_pass_accept(te, unityping_round(e)) == unityping_satisf(te, e)",
    rw([thm("unityping_round"), thm("unityping_solve_rec_spec"), thm("unityping_satisf"),
      thm("unityping_agree_nil")] + common))
  let _ = lemma("unityping_makeassign_lookup", (
    $|∀ d : A, ∀ e : \{env}, ∀ x : Positive, ∀ t : A, unityping_lookup(e, x) == SOME(t) →
    #|unityping_makeassign(d, e, x) == t
  ), seq([strip(), asm_rw([mk])]))
  let _ = lemma("unityping_round_false", (
    $|∀ d : A, ∀ e : \{env}, ∀ e' : \{env}, unityping_round(e) == OK((e', F)) →
    #|unityping_satisf(unityping_makeassign(d, e), e)
  ), seq([
    gens, rw([thm("unityping_round"), thm("unityping_satisf")]),
    @tactics.disch_then(h => {
      let agreed = @bool.conjunct2(@drule.match_mp(@bool.spec(tm("(d : A)"), stable))(h))
      seq([@tactics.conj_tac, @tactics.try_tac(@tactics.match_accept_tac(thm("unityping_makeassign_lookup"))),
        @tactics.mp_tac(agreed), rw([thm("unityping_agree"), mk] + common)])
    }),
  ]))
}

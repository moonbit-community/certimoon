// CompCert v3.18, common/Unityping.v. See unityping.mbt for the license.
// Each equivalence gives soundness and completeness for one operation.
// The right-hand side describes exactly the old and new constraints.

///|
let uni_te : String = "∀ te : (Positive) -> A, "

///|
fn uni_lookup_cases(x : String) -> @tactics.Tactic raise {
  @tactics.strip_assume_tac(@bool.ispec(
    tm("unityping_lookup((e : \{uni_env}), (\{x} : Positive))"), @ind_types.cases("option")))
}

///|
fn uni_result_rules() -> Array[@kernel.Thm] raise {
  [@ind_types.injectivity("res"), @ind_types.distinctness("res"),
    @pair.thm("PAIR_EQ"), @pair.thm("FST"), @pair.thm("SND")]
}

///|
fn prove_unityping_satisf() -> Unit raise {
  let env = uni_env
  let te = uni_te
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let q = uni_queue
  let sat = thm("unityping_satisf")
  let agree = thm("unityping_agree")
  let typ = thm("unityping_te_typ")
  let equ = thm("unityping_te_equ")
  let lookup = thm("unityping_lookup")
  let none = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  let _ = lemma("unityping_agree_nil", te + "unityping_agree(te, NIL)", rw([agree, @lists.thm("MEM")]))
  let more = lemma("unityping_agree_cons", te + (
    $|∀ p : (Positive, Positive), ∀ q : \{q}, unityping_agree(te, CONS(p, q)) ==
    #|  (te(FST(p)) == te(SND(p)) && unityping_agree(te, q))
  ), seq([
    rw([agree, @lists.thm("MEM"), @pair.thm("FORALL_PAIR_THM"),
      @pair.thm("FST"), @pair.thm("SND"), @pair.thm("PAIR_EQ")]), meson([]),
  ]))
  let _ = lemma("unityping_satisf_initial", te + "unityping_satisf(te, unityping_initial)",
    rw([sat, thm("unityping_initial"), lookup, typ, equ, thm("ptree_gempty"), none, thm("unityping_agree_nil")]))
  let _ = lemma("unityping_satisf_lookup", te + (
    $|∀ e : \{env}, ∀ x : Positive, ∀ t : A,
    #|unityping_satisf(te, e) → unityping_lookup(e, x) == SOME(t) → te(x) == t
  ), seq([rw([sat]), meson([])]))
  let _ = lemma("unityping_satisf_defer", te + (
    $|∀ e : \{env}, ∀ x : Positive, ∀ y : Positive, unityping_satisf(te, unityping_defer(e, x, y)) ==
    #|  (unityping_satisf(te, e) && te(x) == te(y))
  ), seq([rw([sat, lookup, thm("unityping_defer"), typ, equ, more, @pair.thm("FST"), @pair.thm("SND")]), meson([])]))
  let split = @tactics.prove(tm((
    #|∀ p : Bool, ∀ a : A, ∀ b : A, ∀ c : A,
    #|((if p { a } else { b }) == c) == (p && a == c || !p && b == c)
  )), seq([gens, @class.cond_cases_tac, rw([])]))
  let _ = lemma("unityping_satisf_add", te + (
    $|∀ e : \{env}, ∀ x : Positive, ∀ t : A, unityping_lookup(e, x) == NONE →
    #|  (unityping_satisf(te, unityping_add(e, x, t)) == (unityping_satisf(te, e) && te(x) == t))
  ), seq([
    rw([sat, lookup, thm("unityping_add"), typ, equ, thm("ptree_gsspec"), split, some]),
    gens, @tactics.disch_tac, @tactics.eq_tac, strip(), subst_vars(), meson([none]),
  ]))
  let _ = lemma("unityping_accept_ok", te + "∀ e : \{env}, unityping_accept(te, OK(e)) == unityping_satisf(te, e)",
    rw([thm("unityping_accept"), @ind_types.injectivity("res"), @theorems.thm("UNWIND_THM1")]))
  let _ = lemma("unityping_accept_error", te + "∀ m : List[Errcode], !unityping_accept(te, Error(m))",
    rw([thm("unityping_accept"), @ind_types.distinctness("res")]))
}

///|
fn prove_unityping_set() -> Unit raise {
  let env = uni_env
  let te = uni_te
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let xy = "∀ e : \{env}, ∀ x : Positive, ∀ t : A, "
  let valid = thm("unityping_accept")
  let spec = lemma("unityping_set_spec", te + xy +
    "unityping_accept(te, unityping_set(e, x, t)) == (unityping_satisf(te, e) && te(x) == t)",
    seq([
      gens, rw([thm("unityping_set")]), uni_lookup_cases("x"),
      asm_rw([thm("unityping_accept_ok")]),
      @tactics.try_tac(@class.cond_cases_tac),
      rw([thm("unityping_accept_ok"), thm("unityping_accept_error")]),
      meson([thm("unityping_satisf_add"), thm("unityping_satisf_lookup")]),
    ]))
  let expanded = @simp.rewrite_rule(ths([valid]))(spec)
  let antecedent = te + xy + "∀ e' : \{env}, unityping_set(e, x, t) == OK(e') → unityping_satisf(te, e') → "
  let _ = lemma("unityping_set_incr", antecedent + "unityping_satisf(te, e)", meson([expanded]))
  let _ = lemma("unityping_set_sound", antecedent + "te(x) == t", meson([expanded]))
  let _ = lemma("unityping_set_complete", te + xy + (
    #|unityping_satisf(te, e) → te(x) == t →
    $|  (∃ e' : \{env}, unityping_set(e, x, t) == OK(e') && unityping_satisf(te, e'))
  ), meson([expanded]))
}

///|
fn prove_unityping_set_list() -> Unit raise {
  let env = uni_env
  let te = uni_te
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let valid = thm("unityping_accept")
  let bind = lemma("unityping_accept_bind", te + (
    $|∀ r : Res[B], ∀ f : (B) -> Res[\{env}], unityping_accept(te, bind(r, f)) ==
    #|  (∃ x : B, r == OK(x) && unityping_accept(te, f(x)))
  ), seq([
    gens, @tactics.struct_cases_tac(@bool.ispec(tm("(r : Res[B])"), @ind_types.cases("res"))),
    rw([thm("bind"), thm("unityping_accept_error"), @theorems.thm("UNWIND_THM1")] + uni_result_rules()),
  ]))
  let step = lemma("unityping_accept_then", te + (
    $|∀ r : Res[\{env}], ∀ p : Bool,
    $|(∃ e : \{env}, r == OK(e) && unityping_satisf(te, e) && p) == (unityping_accept(te, r) && p)
  ), seq([rw([valid]), meson([])]))
  let ctx = te + "∀ xs : List[Positive], ∀ ts : List[A], ∀ e : \{env}, "
  let spec = lemma("unityping_set_list_spec", ctx +
    "unityping_accept(te, unityping_set_list(e, xs, ts)) == (unityping_satisf(te, e) && MAP(te, xs) == ts)",
    seq([
      @tactics.gen_tac, @lists.list_induct_tac, gens,
      @tactics.struct_cases_tac(@bool.ispec(tm("(ts : List[A])"), @ind_types.cases("list"))),
      asm_rw([thm("unityping_set_list"), @lists.thm("MAP"), @lists.thm("CONS_11"),
        @lists.thm("NOT_CONS_NIL"), thm("unityping_accept_ok"), thm("unityping_accept_error"),
        bind, step, thm("unityping_set_spec")]),
      meson([]),
    ]))
  let expanded = @simp.rewrite_rule(ths([valid]))(spec)
  let antecedent = ctx + "∀ e' : \{env}, unityping_set_list(e, xs, ts) == OK(e') → unityping_satisf(te, e') → "
  let _ = lemma("unityping_set_list_incr", antecedent + "unityping_satisf(te, e)", meson([expanded]))
  let _ = lemma("unityping_set_list_sound", antecedent + "MAP(te, xs) == ts", meson([expanded]))
  let _ = lemma("unityping_set_list_complete", ctx + (
    #|unityping_satisf(te, e) → MAP(te, xs) == ts →
    $|  (∃ e' : \{env}, unityping_set_list(e, xs, ts) == OK(e') && unityping_satisf(te, e'))
  ), meson([expanded]))
}

///|
// A successful move may return a pending equation instead of assigning
// a type. Record both outcomes and keep the change flag for iteration.
fn uni_move_cases() -> @tactics.Tactic raise {
  seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    rw([thm("unityping_move")]), @class.cond_cases_tac, rw([]),
    uni_lookup_cases("x"), uni_lookup_cases("y"), asm_rw([]),
    @tactics.try_tac(@class.cond_cases_tac), rw([]),
  ])
}

///|
fn prove_unityping_move() -> Unit raise {
  let env = uni_env
  let te = uni_te
  let ctx = "∀ e : \{env}, ∀ x : Positive, ∀ y : Positive, "
  let valid = def("unityping_move_accept", te + (
    $|∀ r : Res[(Bool, \{env})], unityping_move_accept(te, r) ==
    $|  (∃ b : Bool, ∃ e : \{env}, r == OK((b, e)) && unityping_satisf(te, e))
  ))
  let ok = lemma("unityping_move_ok", te +
    "∀ b : Bool, ∀ e : \{env}, unityping_move_accept(te, OK((b, e))) == unityping_satisf(te, e)",
    seq([rw([valid] + uni_result_rules()), meson([])]))
  let err = lemma("unityping_move_error", te + "∀ msg1 : List[Errcode], !unityping_move_accept(te, Error(msg1))",
    rw([valid] + uni_result_rules()))
  let spec = lemma("unityping_move_spec", te + ctx +
    "unityping_move_accept(te, unityping_move(e, x, y)) == (unityping_satisf(te, e) && te(x) == te(y))",
    seq([
      uni_move_cases(), rw([ok, err, thm("unityping_satisf_defer")]),
      meson([thm("unityping_satisf_lookup"), thm("unityping_satisf_add")]),
    ]))
  let expanded = @simp.rewrite_rule(ths([valid]))(spec)
  let premise = "∀ e' : \{env}, ∀ ch : Bool, unityping_move(e, x, y) == OK((ch, e')) → "
  let before = te + ctx + premise + "unityping_satisf(te, e') → "
  let _ = lemma("unityping_move_incr", before + "unityping_satisf(te, e)", meson([expanded]))
  let _ = lemma("unityping_move_sound", before + "te(x) == te(y)", meson([expanded]))
  let _ = lemma("unityping_move_complete", te + ctx + (
    #|unityping_satisf(te, e) → te(x) == te(y) →
    $|  (∃ b : Bool, ∃ e' : \{env}, unityping_move(e, x, y) == OK((b, e')) && unityping_satisf(te, e'))
  ), meson([expanded]))
  let changes = [thm("unityping_add"), thm("unityping_defer"), thm("unityping_te_equ"), thm("unityping_te_typ")]
  let _ = lemma("unityping_move_shape", ctx + premise + (
    #|(unityping_te_equ(e') == unityping_te_equ(e) || unityping_te_equ(e') == CONS((x, y), unityping_te_equ(e))) &&
    #|(ch → unityping_te_equ(e') == unityping_te_equ(e))
  ), seq([
    uni_move_cases(), rw(uni_result_rules()), strip(), subst_vars(), asm_rw(changes), meson([]),
  ]))
  let _ = lemma("unityping_move_false", "∀ d : A, " + ctx + (
    $|∀ e' : \{env}, unityping_move(e, x, y) == OK((F, e')) →
    #|  unityping_te_typ(e') == unityping_te_typ(e) && unityping_makeassign(d, e, x) == unityping_makeassign(d, e, y)
  ), seq([
    uni_move_cases(), rw(uni_result_rules()), strip(), subst_vars(),
    asm_rw(changes + [thm("unityping_makeassign")]),
  ]))
}

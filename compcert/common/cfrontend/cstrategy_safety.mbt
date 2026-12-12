// CompCert Cstrategy's safety and expression-kind lemmas.
// See cstrategy.mbt for the license and scope.

///|
fn cstrategy_define_safe() -> Unit raise {
  def(
    "cstrategy_safe",
    (
      #|∀ ge : Csem_genv, ∀ s : Csem_state, cstrategy_safe(ge, s) ==
      #|  (∀ s' : Csem_state, smallstep_star(csem_step, ge, s, e0, s') →
      #|    (∃ r : Word[32], csem_final_state(s', r)) ||
      #|    (∃ t : List[Event], ∃ s'' : Csem_state, csem_step(ge, s', t, s'')))
    ),
  )
}

///|
fn cstrategy_prove_safe() -> Unit raise {
  let star = "smallstep_star(csem_step, ge, "
  let plus = "smallstep_plus(csem_step, ge, "
  let ge = "∀ ge : Csem_genv"
  let step = tm("csem_step")
  let specialize_step = (name : String) => @bool.ispec(step, thm(name))
  let safe_def = thm("cstrategy_safe")
  let join = (name : String, s1 : String, s2 : String, t : String, s3 : String,
    prefix : @kernel.Thm, suffix : @kernel.Thm) => {
    let first = ["(ge : Csem_genv)", s1, "e0", s2]
    let last = [t, s3, t]
    let rule = specialize_step(name)
    let second = if name == "smallstep_star_trans" {
      specialize(@bool.mp(specialize(rule, first), prefix), last)
    } else {
      @bool.mp(specialize(rule, first + last), prefix)
    }
    let trace = @equal.sym(specialize(thm("E0_left"), [t]))
    @bool.mp(@bool.mp(second, suffix), trace)
  }
  lemma(
    "cstrategy_safe_steps",
    "\{ge}, ∀ s : Csem_state, ∀ s' : Csem_state, cstrategy_safe(ge, s) → \{star}s, e0, s') → cstrategy_safe(ge, s')",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(safe => @tactics.disch_then(prefix => seq([
        rw([safe_def]),
        @tactics.x_gen_tac(tm("(target : Csem_state)")),
        @tactics.disch_then(suffix => {
          let all = @simp.rewrite_rule(@list.List([safe_def]))(safe)
          let reached = join("smallstep_star_trans", "(s : Csem_state)", "(s' : Csem_state)",
            "e0", "(target : Csem_state)", prefix, suffix)
          @tactics.accept_tac(@bool.mp(specialize(all, ["(target : Csem_state)"]), reached))
        }),
      ]))),
    ]),
  )
  for (name, closure, trans) in [
    ("cstrategy_star_safe", star, "smallstep_star_trans"),
    ("cstrategy_plus_safe", plus, "smallstep_star_plus_trans"),
  ] {
    lemma(
      name,
      (
        $|\{ge}, ∀ s1 : Csem_state, ∀ s2 : Csem_state, ∀ t : List[Event], ∀ s3 : Csem_state,
        $|cstrategy_safe(ge, s1) → \{star}s1, e0, s2) →
        $|(cstrategy_safe(ge, s2) → \{closure}s2, t, s3)) → \{closure}s1, t, s3)
      ),
      seq([
        @tactics.repeat_tac(@tactics.gen_tac),
        @tactics.disch_then(safe => @tactics.disch_then(prefix => @tactics.disch_then(suffix_if_safe => {
          let states = ["(ge : Csem_genv)", "(s1 : Csem_state)", "(s2 : Csem_state)"]
          let safe2 = @bool.mp(@bool.mp(specialize(thm("cstrategy_safe_steps"), states), safe), prefix)
          let suffix = @bool.mp(suffix_if_safe, safe2)
          @tactics.accept_tac(join(trans, states[1], states[2], "(t : List[Event])",
            "(s3 : Csem_state)", prefix, suffix))
        }))),
      ]),
    )
  }

  let distinct = @ind_types.distinctness("csem_state")
  lemma(
    "cstrategy_stuckstate_terminal",
    (
      #|∀ ge : Csem_genv,
      #|!(∃ r : Word[32], csem_final_state(Csem_Stuckstate, r)) &&
      #|!(∃ t : List[Event], ∃ s : Csem_state, csem_step(ge, Csem_Stuckstate, t, s))
    ),
    rw([thm("csem_final_state_cases"), thm("csem_step"), thm("csem_estep_cases"),
      thm("csem_sstep_cases"), distinct]),
  )
  let stuck = @bool.conjuncts_rule(thm("csem_estep_rules")).to_array()[3]
  lemma(
    "cstrategy_safe_imm_safe",
    (
      $|\{ge}, ∀ f : Csyntax_function, ∀ C : (Csyntax_expr) -> Csyntax_expr, ∀ a : Csyntax_expr,
      $|∀ k : Csem_cont, ∀ e : Csem_env, ∀ m : Mem, ∀ K : Csem_kind,
      $|cstrategy_safe(ge, Csem_ExprState(f, C(a), k, e, m)) →
      $|csem_context(K, Csem_RV, C) → csem_imm_safe(ge, e, K, a, m)
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(safe => seq([
        @tactics.disch_then(ctx => seq([
          @tactics.thenl(@class.asm_cases_tac(tm("csem_imm_safe(ge, e, K, a, m)")), @list.List([
            @tactics.pop_assum(h => @tactics.accept_tac(h)),
            @tactics.pop_assum(not_immediately_safe => {
              let source = "Csem_ExprState(f, (C : (Csyntax_expr) -> Csyntax_expr)(a), k, e, m)"
              let red = @bool.mp(specialize(stuck, ["(ge : Csem_genv)",
                "(C : (Csyntax_expr) -> Csyntax_expr)", "(f : Csyntax_function)", "(a : Csyntax_expr)",
                "(k : Csem_cont)", "(e : Csem_env)", "(m : Mem)", "(K : Csem_kind)"]),
                @bool.conj(ctx, not_immediately_safe))
              let transition = tm("csem_step(ge, \{source}, NIL, Csem_Stuckstate)")
              let disj = @bool.disj1(red, tm("csem_sstep(ge, \{source}, NIL, Csem_Stuckstate)"))
              let unfold = @simp.rewrite_conv(@list.List([thm("csem_step")]))(transition)
              let step = @kernel.eq_mp(@equal.sym(unfold), disj)
              let silent = @simp.rewrite_rule(@list.List([@equal.gsym(thm("e0"))]))(step)
              let one = specialize(specialize_step("smallstep_star_one"),
                ["(ge : Csem_genv)", source, "e0", "Csem_Stuckstate"])
              let reached = @bool.mp(one, silent)
              let all = @simp.rewrite_rule(@list.List([safe_def]))(safe)
              let impossible = @bool.mp(specialize(all, ["Csem_Stuckstate"]), reached)
              let terminal = specialize(thm("cstrategy_stuckstate_terminal"), ["(ge : Csem_genv)"])
              seq([@tactics.assume_tac(impossible), @tactics.assume_tac(terminal), meson([])])
            }),
          ])),
        ])),
      ])),
    ]),
  )
}

///|
fn cstrategy_define_expr_kind() -> Unit raise {
  def(
    "cstrategy_expr_kind",
    (
      #|∀ a : Csyntax_expr, cstrategy_expr_kind(a) == match a {
      #|  Csyntax_Eloc(b, ofs, bf, ty) => Csem_LV;
      #|  Csyntax_Evar(id, ty) => Csem_LV;
      #|  Csyntax_Ederef(r, ty) => Csem_LV;
      #|  Csyntax_Efield(r, f, ty) => Csem_LV;
      #|  other => Csem_RV
      #|}
    ),
  )
}

///|
// Reduce constructor matches after unfolding the corresponding definition.
fn cstrategy_reduce_matches() -> @tactics.Tactic {
  @tactics.conv_tac(@equal.top_depth_conv(@ind_types.match_conv))
}

///|
fn cstrategy_prove_kinds() -> Unit raise {
  let ge = "∀ ge : Csem_genv"
  let env = "\{ge}, ∀ e : Csem_env"
  let args = "∀ a : Csyntax_expr, ∀ m : Mem"
  let output = "∀ a' : Csyntax_expr, ∀ m' : Mem"
  let reduce_kind = seq([rw([thm("cstrategy_expr_kind")]), cstrategy_reduce_matches(), rw([])])
  for (name, statement, relation) in [
    ("lred_kind", "\{env}, \{args}, \{output}, csem_lred(ge, e, a, m, a', m') → cstrategy_expr_kind(a) == Csem_LV", "csem_lred"),
    ("rred_kind", "\{ge}, \{args}, ∀ t : List[Event], \{output}, csem_rred(ge, a, m, t, a', m') → cstrategy_expr_kind(a) == Csem_RV", "csem_rred"),
    ("callred_kind",
      (
        $|\{ge}, \{args}, ∀ fd : Csyntax_fundef, ∀ args : List[Val], ∀ ty : Ctypes_type,
        $|csem_callred(ge, a, m, fd, args, ty) → cstrategy_expr_kind(a) == Csem_RV
      ), "csem_callred"),
  ] {
    lemma(
      "cstrategy_" + name, statement,
      seq([@tactics.match_mp_tac(thm(relation + "_induct")), strip(), reduce_kind]),
    )
  }
  let outer = "∀ from : Csem_kind, ∀ to : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_expr"
  let kind = "cstrategy_expr_kind(a)"
  let kind_body = "\{kind} == from → cstrategy_expr_kind(C(a)) == to"
  let kind_context = "\{outer}, csem_context(from, to, C) → (∀ a : Csyntax_expr, \{kind_body})"
  let accept = @tactics.first_assum(h => @tactics.accept_tac(h))
  let kind_case = seq([strip(), @tactics.orelse_tac(accept, reduce_kind)])
  lemma(
    "cstrategy_context_kind",
    "∀ a : Csyntax_expr, \{outer}, csem_context(from, to, C) → \{kind_body}",
    seq([
      have(
        kind_context,
        seq([
          have(
            "(\{kind_context}) && (∀ from : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_exprlist, csem_contextlist(from, C) → T)",
            cstrategy_context_induct("csem_context_induct", [
              "(from : Csem_kind) => (to : Csem_kind) => (C : (Csyntax_expr) -> Csyntax_expr) => ∀ a : Csyntax_expr, \{kind_body}",
              "(from : Csem_kind) => (C : (Csyntax_expr) -> Csyntax_exprlist) => T",
            ], Array::make(cstrategy_context_rules().length(), kind_case)),
          ),
          meson([]),
        ]),
      ),
      meson([]),
    ]),
  )
  lemma(
    "cstrategy_imm_safe_kind",
    "\{env}, ∀ k : Csem_kind, \{args}, csem_imm_safe(ge, e, k, a, m) → \{kind} == k",
    seq([
      @tactics.match_mp_tac(thm("csem_imm_safe_induct")),
      strip(),
      @tactics.first(@list.List([
        seq([reduce_kind, @tactics.fail_tac("Expected a constructor kind")]),
        meson([thm("cstrategy_context_kind"), thm("cstrategy_lred_kind"),
          thm("cstrategy_rred_kind"), thm("cstrategy_callred_kind")]),
      ])),
    ]),
  )
  lemma(
    "cstrategy_safe_expr_kind",
    (
      $|\{ge}, ∀ from : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_expr, ∀ f : Csyntax_function,
      $|∀ a : Csyntax_expr, ∀ k : Csem_cont, ∀ e : Csem_env, ∀ m : Mem,
      $|csem_context(from, Csem_RV, C) → cstrategy_safe(ge, Csem_ExprState(f, C(a), k, e, m)) →
      $|\{kind} == from
    ),
    meson([thm("cstrategy_safe_imm_safe"), thm("cstrategy_imm_safe_kind")]),
  )
}

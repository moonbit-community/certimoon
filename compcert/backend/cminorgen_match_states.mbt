// CompCert v3.18, Cminorgenproof.v, matching control flow.
// See cminorgen.mbt for the license. The source global environment
// is explicit in match_states and is only used by match_callstack.

///|
let cminorgen_cont_args : String = (
  #|∀ k : Csharpminor_cont, ∀ tk : Cminor_cont, ∀ ce : Cminorgen_compilenv,
  #|∀ xe : Cminorgen_exit_env, ∀ cs : Cminorgen_callstack,
)

///|
let cminorgen_cont : String = "cminorgen_match_cont(k, tk, ce, xe, cs)"

///|
fn define_cminorgen_match_states() -> Unit raise {
  let cont = cminorgen_cont_args
  let matched = cminorgen_cont
  let body = "cminorgen_transl_funbody(ce, sz, func) == OK(tf)"
  let tr = "cminorgen_transl_stmt(ce, xe, s) == OK(ts)"
  let frame = cminorgen_frame_term
  let extra = "∀ func : Csharpminor_function, ∀ sz : Int, ∀ k : Csharpminor_cont, ∀ tk : Cminor_cont, " +
    "∀ xe : Cminorgen_exit_env, ∀ cs : Cminorgen_callstack, " + cminorgen_frame_args
  // An extra Kseq exposes the first statement of a switch suffix.
  // A false entry in xe marks a block introduced by translation.
  relation("cminorgen_match_cont",
    "(Csharpminor_cont, Cminor_cont, Cminorgen_compilenv, Cminorgen_exit_env, Cminorgen_callstack) -> Bool", [
      (
        #|∀ ce : Cminorgen_compilenv, ∀ xe : Cminorgen_exit_env,
        #|cminorgen_match_cont(Csharpminor_Kstop, Cminor_Kstop, ce, xe, NIL)
      ),
      cont + (
        $|∀ s : Csharpminor_stmt, ∀ ts : Cminor_stmt, \{tr} && \{matched} →
        $|cminorgen_match_cont(Csharpminor_Kseq(s, k), Cminor_Kseq(ts, tk), ce, xe, cs)
      ),
      cont + (
        $|∀ s : Csharpminor_stmt, ∀ s2 : Csharpminor_stmt, ∀ ts : Cminor_stmt,
        $|\{tr} && cminorgen_match_cont(Csharpminor_Kseq(s2, k), tk, ce, xe, cs) →
        $|cminorgen_match_cont(Csharpminor_Kseq(Csharpminor_Sseq(s, s2), k), Cminor_Kseq(ts, tk), ce, xe, cs)
      ),
      cont + matched + " → cminorgen_match_cont(Csharpminor_Kblock(k), Cminor_Kblock(tk), ce, CONS(T, xe), cs)",
      cont + matched + " → cminorgen_match_cont(k, Cminor_Kblock(tk), ce, CONS(F, xe), cs)",
      extra + (
        $|∀ optid : Option[Positive], ∀ ce' : Cminorgen_compilenv,
        $|\{body} && \{matched} →
        $|cminorgen_match_cont(Csharpminor_Kcall(optid, func, e, le, k),
        $|  Cminor_Kcall(optid, tf, Vptr(sp, integers_zero), te, tk), ce', NIL, CONS(\{frame}, cs))
      ),
    ])
  let stack = (frames : String) =>
    "cminorgen_match_callstack(ge, f, m, tm, \{frames}, mem_nextblock(m), mem_nextblock(tm))"
  let running = cminorgen_stack_args + extra + "∀ s : Csharpminor_stmt, ∀ ts : Cminor_stmt, "
  let common = "\{body} && \{tr} && mem_inject(f, m, tm) && " + stack("CONS(\{frame}, cs)") + " && "
  let target = "Cminor_State(tf, ts, tk, Vptr(sp, integers_zero), te, tm)"
  let suspended = cminorgen_stack_args + (
    #|∀ k : Csharpminor_cont, ∀ tk : Cminor_cont, ∀ ce : Cminorgen_compilenv, ∀ cs : Cminorgen_callstack,
  )
  let saved = "mem_inject(f, m, tm) && " + stack("cs") + " && cminorgen_match_cont(k, tk, ce, NIL, cs)"
  relation("cminorgen_match_states", "(Csharpminor_genv, Csharpminor_state, Cminor_state) -> Bool", [
    running + common + matched + " → cminorgen_match_states(ge, Csharpminor_State(func, s, k, e, le, m), \{target})",
    running + "∀ s2 : Csharpminor_stmt, " + common + (
      $|cminorgen_match_cont(Csharpminor_Kseq(s2, k), tk, ce, xe, cs) →
      $|cminorgen_match_states(ge, Csharpminor_State(func, Csharpminor_Sseq(s, s2), k, e, le, m), \{target})
    ),
    suspended + (
      $|∀ fd : Csharpminor_fundef, ∀ tfd : Cminor_fundef, ∀ args : List[Val], ∀ targs : List[Val],
      $|cminorgen_transl_fundef(fd) == OK(tfd) && \{saved} && csharpminor_is_call_cont(k) &&
      $|val_inject_list(f, args, targs) →
      $|cminorgen_match_states(ge, Csharpminor_Callstate(fd, args, k, m), Cminor_Callstate(tfd, targs, tk, tm))
    ),
    suspended + (
      $|∀ v : Val, ∀ tv : Val, \{saved} && val_inject(f, v, tv) →
      $|cminorgen_match_states(ge, Csharpminor_Returnstate(v, k, m), Cminor_Returnstate(tv, tk, tm))
    ),
  ])
}

///|
fn prove_cminorgen_match_cont() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let opt = [@ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]
  lemma("cminorgen_val_inject_function_pointer",
    (
      $|∀ ge : Csharpminor_genv, ∀ bound : Positive, ∀ v : Val, ∀ fd : Csharpminor_fundef,
      $|∀ f : \{op_injection_type}, ∀ tv : Val, genv_find_funct(ge, v) == SOME(fd) →
      $|cminorgen_match_globalenvs(ge, f, bound) → val_inject(f, v, tv) → tv == v
    ),
    seq([
      gens, cminorgen_intros(2, h => {
        let globals = @bool.conjuncts_rule(@simp.rewrite_rule(@list.List([thm("cminorgen_match_globalenvs")]))(h[1])).to_array()
        @tactics.choose_then(eq => {
          let ptr = @simp.rewrite_rule(@list.List([eq, thm("genv_find_funct_find_funct_ptr")]))(h[0])
          let fixed = @drule.match_mp(globals[0])(@drule.match_mp(globals[3])(ptr))
          seq([
            rw([eq, thm("val_inject_ptr_l"), fixed] + opt), strip, subst_vars(),
            rw([thm("val_integers_add_repr_zero")]),
          ])
        })(cminorgen_apply("genv_find_funct_inv", [h[0]]))
      }),
    ]))
  let rules = thm("cminorgen_match_cont_rules")
  let induct = @ind_defs.derive_strong_induction((rules, thm("cminorgen_match_cont_induct")))
  let cases = @bool.conjuncts_rule(rules).to_array()
  lemma("cminorgen_match_call_cont",
    cminorgen_cont_args + cminorgen_cont + " → cminorgen_match_cont(csharpminor_call_cont(k), cminor_call_cont(tk), ce, NIL, cs)",
    seq([
      @tactics.match_mp_tac(induct), rw([thm("csharpminor_call_cont"), thm("cminor_call_cont"), cases[0]]),
      strip, op_meson([cases[5]]),
    ]))
}

///|
/// Extra switch blocks may still be on the target continuation. Pop
/// them with silent skip steps before the implicit function return.
fn prove_cminorgen_is_call_cont() -> Unit raise {
  let tm = @common.tm
  let env = "∀ tge : Cminor_genv, ∀ tf : Cminor_function, ∀ sp : Val, ∀ te : Cminor_env, ∀ tm : Mem, "
  let star = (k : String) =>
    "smallstep_star(cminor_step, tge, Cminor_State(tf, Cminor_Sskip, \{k}, sp, te, tm), e0, Cminor_State(tf, Cminor_Sskip, tk', sp, te, tm))"
  let skip = @bool.conjuncts_rule(thm("cminor_step_rules")).to_array()[1]
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let pop = @tactics.prove(tm(env + "∀ tk : Cminor_cont, ∀ tk' : Cminor_cont, " +
    star("tk") + " → " + star("Cminor_Kblock(tk)")),
    seq([
      gens, @tactics.disch_then(tail => {
        let step = @bool.ispecl(@list.List([
          tm("(tge : Cminor_genv)"), tm("(tf : Cminor_function)"), tm("(tk : Cminor_cont)"),
          tm("(sp : Val)"), tm("(te : Cminor_env)"), tm("(tm : Mem)"),
        ]), skip)
        let prefix = cminorgen_apply("smallstep_star_left", [step, tail])
        seq([@tactics.match_mp_tac(prefix), rw([thm("eapp"), @lists.thm("APPEND")])])
      }),
    ]))
  let rules = thm("cminorgen_match_cont_rules")
  let cases = @bool.conjuncts_rule(rules).to_array()
  let induct = @ind_defs.derive_strong_induction((rules, thm("cminorgen_match_cont_induct")))
  let immediate = @tactics.prove(tm(
    "∀ k : Csharpminor_cont, ∀ tk : Cminor_cont, ∀ ce : Cminorgen_compilenv, ∀ cs : Cminorgen_callstack, " + env +
    "cminor_is_call_cont(tk) && cminorgen_match_cont(k, tk, ce, NIL, cs) → " +
    "(∃ tk' : Cminor_cont, " + star("tk") + " && cminor_is_call_cont(tk') && cminorgen_match_cont(k, tk', ce, NIL, cs))"),
    seq([strip, @tactics.exists_tac(tm("(tk : Cminor_cont)")),
      @simp.asm_rewrite_tac(@list.List([thm("smallstep_star_refl")]))]))
  let match_conv = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let source = thm("csharpminor_is_call_cont")
  lemma("cminorgen_match_is_call_cont",
    cminorgen_cont_args + cminorgen_cont + " → (csharpminor_is_call_cont(k) → (" + env +
    "(∃ tk' : Cminor_cont, " + star("tk") + " && cminor_is_call_cont(tk') && cminorgen_match_cont(k, tk', ce, NIL, cs))))",
    seq([
      @tactics.match_mp_tac(induct), @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac),
        @list.List([0, 1, 2, 3, 4, 5].map(i => {
          if i == 4 {
            seq([strip, op_meson([pop])])
          } else if i == 0 || i == 5 {
            seq([
              strip, stage("return", @tactics.match_mp_tac(immediate)), rw([thm("cminor_is_call_cont")]),
              match_conv, rw([]), op_meson([cases[i]]),
            ])
          } else {
            seq([rw([source]), match_conv, rw([])])
          }
        }))),
    ]))
}

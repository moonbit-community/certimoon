// Cshmgenproof.v, continuation and state matching.
// See cshmgenproof.mbt for the license.

///|
fn define_cshmgen_match_states() -> Unit raise {
  let programs = "Clight_program, Csharpminor_program"
  let ps = "∀ prog : Clight_program, ∀ tp : Csharpminor_program"
  let r = "cshmgen_match_cont(prog, tp,"
  let s = "cshmgen_match_states(prog, tp,"
  let cont = "∀ ce : Ctypes_composite_env, ∀ rt : Ctypes_type, ∀ nbrk : Num, ∀ ncnt : Num"
  let k = "∀ k : Clight_cont, ∀ tk : Csharpminor_cont"
  let cunit = "∀ cu : Clight_program"
  let ce = "ctypes_prog_comp_env(cu)"
  let env = "∀ e : Clight_env, ∀ te : Csharpminor_env, ∀ le : Clight_temp_env"
  let menv = "cshmgen_match_env(ctypes_prog_comp_env(prog), e, te)"
  let fnrel = "cshmgen_transl_function(\{ce}, f) == OK(tf)"
  let in_unit = "ctypes_linkorder_program(cu, prog)"
  let stmt = (brk : String, cnt : String, cs : String, ts : String) =>
    "cshmgen_transl_statement(ce, rt, \{brk}, \{cnt}, \{cs}) == OK(\{ts})"
  relation("cshmgen_match_transl", "(Csharpminor_stmt, Csharpminor_cont, Csharpminor_stmt, Csharpminor_cont) -> Bool", [
    "∀ s : Csharpminor_stmt, ∀ k : Csharpminor_cont, cshmgen_match_transl(s, k, s, k)",
    "∀ s : Csharpminor_stmt, ∀ k : Csharpminor_cont, cshmgen_match_transl(Csharpminor_Sblock(s), k, s, Csharpminor_Kblock(k))",
  ])
  let loop_body = "Csharpminor_Sloop(Csharpminor_Sseq(Csharpminor_Sblock(ts1), ts2))"
  let loop2 = "Csharpminor_Kseq(\{loop_body}, Csharpminor_Kblock(tk))"
  let loop_args = "∀ s1 : Clight_statement, ∀ s2 : Clight_statement, ∀ ts1 : Csharpminor_stmt, ∀ ts2 : Csharpminor_stmt"
  let loop_premise = "\{stmt("1", "0", "s1", "ts1")} && \{stmt("0", "SUC(ncnt)", "s2", "ts2")} && \{r} ce, rt, nbrk, ncnt, k, tk)"
  let call = "∀ f : Clight_function, ∀ tf : Csharpminor_function, ∀ br : Num, ∀ cn : Num"
  let call_premise = "\{in_unit} && \{fnrel} && \{menv} && \{r} \{ce}, clight_fn_return(f), br, cn, k, tk)"
  relation("cshmgen_match_cont", "(\{programs}, Ctypes_composite_env, Ctypes_type, Num, Num, Clight_cont, Csharpminor_cont) -> Bool", [
    "\{ps}, \{cont}, \{r} ce, rt, nbrk, ncnt, Clight_Kstop, Csharpminor_Kstop)",
    (
      $|\{ps}, \{cont}, \{k}, ∀ s : Clight_statement, ∀ ts : Csharpminor_stmt,
      $|\{stmt("nbrk", "ncnt", "s", "ts")} && \{r} ce, rt, nbrk, ncnt, k, tk) →
      $|\{r} ce, rt, nbrk, ncnt, Clight_Kseq(s, k), Csharpminor_Kseq(ts, tk))
    ),
    (
      $|\{ps}, \{cont}, \{k}, \{loop_args}, \{loop_premise} →
      $|\{r} ce, rt, 1, 0, Clight_Kloop1(s1, s2, k), Csharpminor_Kblock(Csharpminor_Kseq(ts2, \{loop2})))
    ),
    (
      $|\{ps}, \{cont}, \{k}, \{loop_args}, \{loop_premise} →
      $|\{r} ce, rt, 0, SUC(ncnt), Clight_Kloop2(s1, s2, k), \{loop2})
    ),
    (
      $|\{ps}, \{cont}, \{k}, \{r} ce, rt, nbrk, ncnt, k, tk) →
      $|\{r} ce, rt, 0, SUC(ncnt), Clight_Kswitch(k), Csharpminor_Kblock(tk))
    ),
    (
      $|\{ps}, \{cont}, \{k}, \{call}, \{env}, \{cunit}, ∀ id : Option[Positive], \{call_premise} →
      $|\{r} ce, rt, nbrk, ncnt, Clight_Kcall(id, f, e, le, k), Csharpminor_Kcall(id, tf, te, le, tk))
    ),
    (
      $|\{ps}, \{cont}, \{k}, \{call}, \{env}, \{cunit}, ∀ id : Positive, ∀ a : Csharpminor_expr,
      $|\{call_premise} &&
      $|  (∀ v : Val, ∀ e' : Csharpminor_env, ∀ le' : Csharpminor_temp_env, ∀ m : Mem,
      $|   ctyping_wt_val(v, rt) → ptree_get(id, le') == SOME(v) →
      $|   csharpminor_eval_expr(genv_globalenv(tp), e', le', m, a, v)) →
      $|\{r} ce, rt, nbrk, ncnt, Clight_Kcall(SOME(id), f, e, le, k),
      $|  Csharpminor_Kcall(SOME(id), tf, te, le, Csharpminor_Kseq(Csharpminor_Sset(id, a), tk)))
    ),
  ])
  relation("cshmgen_match_states", "(\{programs}, Clight_state, Csharpminor_state) -> Bool", [
    (
      $|\{ps}, \{cunit}, \{env}, \{k}, ∀ tk' : Csharpminor_cont, ∀ nbrk : Num, ∀ ncnt : Num,
      $|∀ f : Clight_function, ∀ tf : Csharpminor_function, ∀ q : Clight_statement, ∀ ts : Csharpminor_stmt, ∀ ts' : Csharpminor_stmt, ∀ m : Mem,
      $|\{in_unit} && \{fnrel} &&
      $|cshmgen_transl_statement(\{ce}, clight_fn_return(f), nbrk, ncnt, q) == OK(ts) &&
      $|cshmgen_match_transl(ts, tk, ts', tk') && \{menv} &&
      $|\{r} \{ce}, clight_fn_return(f), nbrk, ncnt, k, tk) →
      $|\{s} Clight_State(f, q, k, e, le, m), Csharpminor_State(tf, ts', tk', te, le, m))
    ),
    (
      $|\{ps}, \{cunit}, \{k}, ∀ ce : Ctypes_composite_env, ∀ fd : Clight_fundef, ∀ tf : Csharpminor_fundef,
      $|∀ args : List[Val], ∀ tyargs : List[Ctypes_type], ∀ rt : Ctypes_type, ∀ cc : Calling_convention, ∀ m : Mem,
      $|\{in_unit} && cshmgen_match_fundef(cu, fd, tf) &&
      $|\{r} ce, rt, 0, 0, k, tk) && clight_is_call_cont(k) &&
      $|clight_type_of_fundef(fd) == Ctypes_Tfunction(tyargs, rt, cc) &&
      $|val_has_argtype_list(args, MAP(ctypes_argtype_of_type, tyargs)) →
      $|\{s} Clight_Callstate(fd, args, k, m), Csharpminor_Callstate(tf, args, tk, m))
    ),
    (
      $|\{ps}, \{k}, ∀ ce : Ctypes_composite_env, ∀ rt : Ctypes_type, ∀ v : Val, ∀ m : Mem,
      $|\{r} ce, rt, 0, 0, k, tk) && ctyping_wt_val(v, rt) →
      $|\{s} Clight_Returnstate(v, k, m), Csharpminor_Returnstate(v, tk, m))
    ),
  ])
}

///|
fn prove_cshmgen_match_transl_step() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let steps = @bool.conjuncts_rule(thm("csharpminor_step_rules")).to_array()
  let e0 = thm("e0")
  lemma("cshmgen_match_transl_step",
    (
      #|∀ ge : Csharpminor_genv, ∀ s : Csharpminor_stmt, ∀ k : Csharpminor_cont,
      #|∀ s' : Csharpminor_stmt, ∀ k' : Csharpminor_cont,
      #|∀ f : Csharpminor_function, ∀ te : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem,
      #|cshmgen_match_transl(Csharpminor_Sblock(s), k, s', k') →
      #|smallstep_star(csharpminor_step, ge, Csharpminor_State(f, s', k', te, le, m), e0,
      #|  Csharpminor_State(f, s, Csharpminor_Kblock(k), te, le, m))
    ), seq([
      strip, cshmgen_invert("cshmgen_match_transl"),
      @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([@ind_types.injectivity("csharpminor_stmt")]))),
      subst_vars(),
      @tactics.first(@list.List([
        @tactics.match_accept_tac(thm("smallstep_star_refl")),
        seq([@tactics.match_mp_tac(thm("smallstep_star_one")), rw([e0]), @tactics.match_accept_tac(steps[10])]),
      ])),
    ]))
}

///|
fn prove_cshmgen_continuations() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let arguments = (
    #|∀ prog : Clight_program, ∀ tp : Csharpminor_program,
    #|∀ ce : Ctypes_composite_env, ∀ rt : Ctypes_type, ∀ nbrk : Num, ∀ ncnt : Num,
    #|∀ k : Clight_cont, ∀ tk : Csharpminor_cont,
  )
  let extras = "∀ ce' : Ctypes_composite_env, ∀ nbrk' : Num, ∀ ncnt' : Num, "
  let matched = "cshmgen_match_cont(prog, tp, ce, rt, nbrk, ncnt, k, tk)"
  let rules = thm("cshmgen_match_cont_rules")
  let induct = @ind_defs.derive_strong_induction((rules, thm("cshmgen_match_cont_induct")))
  let clauses = @bool.conjuncts_rule(rules).to_array()
  let call = (i : Int) => seq([
    @tactics.match_mp_tac(clauses[i]),
    @tactics.exists_tac(tm("(br : Num)")), @tactics.exists_tac(tm("(cn : Num)")),
    @tactics.exists_tac(tm("(cu : Clight_program)")),
    asm_rw([]),
  ])
  let call_cont_defs = [thm("clight_call_cont"), thm("csharpminor_call_cont")]
  lemma("cshmgen_match_cont_call_cont",
    "\{arguments} \{matched} → (\{extras} cshmgen_match_cont(prog, tp, ce', rt, nbrk', ncnt', clight_call_cont(k), csharpminor_call_cont(tk)))",
    seq([
      @tactics.match_mp_tac(induct), @tactics.repeat_tac(@tactics.conj_tac), strip,
      rw(call_cont_defs),
      @tactics.first(@list.List([
        @tactics.match_accept_tac(clauses[0]),
        @tactics.first_assum(h => @tactics.match_accept_tac(h)),
        call(6), call(5),
      ])),
    ]))
  let make_call = seq([
    gens, strip,
    @tactics.first(@list.List([@tactics.match_accept_tac(clauses[0]), call(6), call(5)])),
  ])
  let src = "clight_is_call_cont(k)"
  lemma("cshmgen_match_cont_is_call_cont",
    "\{arguments} \{matched} → \{src} → (\{extras} cshmgen_match_cont(prog, tp, ce', rt, nbrk', ncnt', k, tk) && csharpminor_is_call_cont(tk))",
    seq([
      gens, @tactics.disch_tac, cshmgen_invert("cshmgen_match_cont"), subst_vars(),
      rw([thm("clight_is_call_cont"), thm("csharpminor_is_call_cont")]), cshmgen_match_conv(), rw([]), make_call,
    ]))
}

///|
fn prove_cshmgen_match_states_skip() -> Unit raise {
  let tm = @common.tm
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let args = (
    #|∀ prog : Clight_program, ∀ tp : Csharpminor_program, ∀ cu : Clight_program,
    #|∀ f : Clight_function, ∀ tf : Csharpminor_function,
    #|∀ e : Clight_env, ∀ te : Csharpminor_env, ∀ le : Clight_temp_env,
    #|∀ k : Clight_cont, ∀ tk : Csharpminor_cont, ∀ br : Num, ∀ cn : Num, ∀ m : Mem,
  )
  let cenv = "ctypes_prog_comp_env(cu)"
  let clauses = @bool.conjuncts_rule(thm("cshmgen_match_states_rules")).to_array()
  lemma("cshmgen_match_states_skip",
    (
      $|\{args} ctypes_linkorder_program(cu, prog) → cshmgen_transl_function(\{cenv}, f) == OK(tf) →
      $|cshmgen_match_env(ctypes_prog_comp_env(prog), e, te) →
      $|cshmgen_match_cont(prog, tp, \{cenv}, clight_fn_return(f), br, cn, k, tk) →
      $|cshmgen_match_states(prog, tp, Clight_State(f, Clight_Sskip, k, e, le, m),
      $|Csharpminor_State(tf, Csharpminor_Sskip, tk, te, le, m))
    ),
    seq([
      strip, @tactics.match_mp_tac(clauses[0]),
      @tactics.exists_tac(tm("(cu : Clight_program)")), @tactics.exists_tac(tm("(tk : Csharpminor_cont)")),
      @tactics.exists_tac(tm("(br : Num)")), @tactics.exists_tac(tm("(cn : Num)")),
      @tactics.exists_tac(tm("Csharpminor_Sskip")),
      @simp.asm_rewrite_tac(@list.List([
        thm("cshmgen_transl_statement"), thm("cshmgen_match_transl_rules"),
      ])),
    ]))
}

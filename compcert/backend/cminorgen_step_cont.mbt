// CompCert v3.18, Cminorgenproof.v, dependent induction on match_cont.
// See cminorgen.mbt for the license. A source skip or exit can cross
// several target frames because switches insert sequences and blocks.

///|
fn cminorgen_pop_direct(kind : Int, clause : Int) -> @tactics.Tactic {
  g => {
    let fact = (s : String) => cminorgen_fact(g, s)
    let mk = fact("cminorgen_match_cont")
    let tr = if kind == 0 {
      fact("cminorgen_transl_stmt")
    } else if kind == 12 || kind == 14 {
      let exit = @tactics.prove(@common.tm(cminorgen_label_args + (
        #|∀ n : Num, cminorgen_transl_stmt(ce, xe, Csharpminor_Sexit(n)) == OK(Cminor_Sexit(cminorgen_shift_exit(xe, n)))
      )), rw([thm("cminorgen_transl_stmt")]))
      let args = @basics.strip_comb(@kernel.concl(mk)).1
      @bool.specl(@list.List([args.unsafe_nth(2), args.unsafe_nth(3), @common.tm("(n : Num)")]), exit)
    } else {
      cminorgen_skip(mk)
    }
    let matched = cminorgen_constructor("cminorgen_match_states", if clause == 2 { 1 } else { 0 }, [
      fact("cminorgen_transl_funbody"), tr, fact("mem_inject"), fact("cminorgen_match_callstack"), mk,
    ])
    seq([
      @tactics.exists_tac(@kernel.rand(@kernel.concl(matched))),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([
          rw([thm("cminorgen_shift_exit"), @nums.thm("NOT_SUC"), @arith.thm("PRE")]),
          @tactics.match_mp_tac(thm("smallstep_plus_one")),
          @tactics.match_accept_tac(cminorgen_constructor("cminor_step", kind, [])),
        ]),
        @tactics.accept_tac(matched),
      ])),
    ])(g)
  }
}

///|
/// Prefix the induction hypothesis with one silent step across either
/// an inserted Kblock or the extra Kseq for a switch suffix.
fn cminorgen_pop_extra(rule : Int) -> @tactics.Tactic {
  g => {
    let fact = (s : String) => cminorgen_fact(g, s)
    let ih = g.0.to_array().filter(h => @basics.is_forall(@kernel.concl(h.1)))
    guard ih is [(_, hypothesis)] else { raise Failure("missing continuation induction hypothesis") }
    let (_, body) = @basics.strip_forall(@kernel.concl(hypothesis))
    let (eq, _) = @basics.dest_imp(body)
    let mut path = @drule.match_mp(hypothesis)(@kernel.refl(@kernel.dest_eq(eq).0))
    for name in ["cminorgen_transl_funbody", "mem_inject", "cminorgen_match_callstack"] {
      path = @drule.match_mp(path)(fact(name))
    }
    @tactics.choose_then(post => {
      let (run, matched) = @bool.conj_pair(post)
      let tail = cminorgen_apply("smallstep_plus_star", [run])
      let args = @basics.strip_comb(@kernel.concl(run)).1
      let silent = @common.tm("(NIL : List[Event])")
      let left = @bool.ispecl(@list.List([
        @common.tm("cminor_step"), args.unsafe_nth(1),
        @basics.strip_comb(@basics.dest_conj(@basics.dest_exists(g.1).1).0).1.unsafe_nth(2),
        silent, args.unsafe_nth(2), silent, args.unsafe_nth(4), silent,
      ]), thm("smallstep_plus_left"))
      seq([
        @tactics.exists_tac(args.unsafe_nth(4)), rw([matched]),
        @tactics.thenl(cminorgen_premises(left), @list.List([
          seq([rw([thm("cminorgen_shift_exit")]), @tactics.match_accept_tac(cminorgen_constructor("cminor_step", rule, []))]),
          @tactics.accept_tac(tail), rw([thm("eapp"), @lists.thm("APPEND")]),
        ])),
      ])
    })(path)(g)
  }
}

///|
fn prove_cminorgen_pop() -> Unit raise {
  let rules = thm("cminorgen_match_cont_rules")
  let induct = @ind_defs.derive_strong_induction((rules, thm("cminorgen_match_cont_induct")))
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let distinct = @ind_types.distinctness("csharpminor_cont")
  let inject = @ind_types.injectivity("csharpminor_cont")
  let decompose = @tactics.first_x_assum(h => {
    let lhs = @kernel.dest_eq(@kernel.concl(h)).0
    let (head, _) = @basics.strip_comb(lhs)
    guard head is Const(name, _) && (name == "Csharpminor_Kseq" || name == "Csharpminor_Kblock") else {
      raise Failure("expected a continuation equality")
    }
    @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List([inject]))(h))
  })
  for (kind, name, src, dest) in [
    (0, "skip_seq", "Cminor_Sskip", "next"),
    (1, "skip_block", "Cminor_Sskip", "Csharpminor_Sskip"),
    (12, "exit_seq", "Cminor_Sexit(cminorgen_shift_exit(xe, n))", "Csharpminor_Sexit(n)"),
    (13, "exit_block_zero", "Cminor_Sexit(cminorgen_shift_exit(xe, 0))", "Csharpminor_Sskip"),
    (14, "exit_block_succ", "Cminor_Sexit(cminorgen_shift_exit(xe, SUC(n)))", "Csharpminor_Sexit(n)"),
  ] {
    let is_seq = kind == 0 || kind == 12
    let with_n = kind == 12 || kind == 14
    let env = "∀ tge : Cminor_genv, " + (if with_n { "∀ n : Num, " } else { "" })
    let top = if is_seq { "∀ next : Csharpminor_stmt, k == Csharpminor_Kseq(next, rest)" } else { "k == Csharpminor_Kblock(rest)" }
    let case_tacs = [0, 1, 2, 3, 4, 5].map(i => {
      if i == 4 {
        let step = if kind < 2 { 1 } else { 14 }
        stage(name + " extra block", seq([strip, subst_vars(), cminorgen_pop_extra(step)]))
      } else if (is_seq && (i == 1 || i == 2)) || (!is_seq && i == 3) {
        let pop = if kind == 12 && i == 2 { cminorgen_pop_extra(12) } else { cminorgen_pop_direct(kind, i) }
        stage(name + " pop " + i.to_string(), seq([strip, decompose, subst_vars(), pop]))
      } else {
        rw([distinct])
      }
    })
    lemma("cminorgen_" + name,
      env + cminorgen_cont_args + cminorgen_cont + " → (∀ rest : Csharpminor_cont, " + top + " → (" +
      cminorgen_stack_args + (
        $|∀ func : Csharpminor_function, ∀ sz : Int, ∀ tf : Cminor_function, ∀ e : Csharpminor_env,
        $|∀ le : Csharpminor_temp_env, ∀ te : Cminor_env, ∀ sp : Positive, ∀ lo : Positive, ∀ hi : Positive,
        $|cminorgen_transl_funbody(ce, sz, func) == OK(tf) → mem_inject(f, m, tm) →
        $|cminorgen_match_callstack(ge, f, m, tm, CONS(\{cminorgen_frame_term}, cs), mem_nextblock(m), mem_nextblock(tm)) →
        $|(∃ r : Cminor_state,
        $|  smallstep_plus(cminor_step, tge, Cminor_State(tf, \{src}, tk, Vptr(sp, integers_zero), te, tm), NIL, r) &&
        $|  cminorgen_match_states(ge, Csharpminor_State(func, \{dest}, rest, e, le, m), r))))
      ),
      seq([
        @tactics.replicate_tac(if with_n { 2 } else { 1 }, @tactics.gen_tac),
        @tactics.match_mp_tac(induct), @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(case_tacs)),
      ]))
  }
}

///|
fn cminorgen_pop_step(name : String, numbered : Bool) -> @tactics.Tactic {
  g => {
    let (ge, _) = cminorgen_target(g)
    let args = if numbered { [ge, @common.tm("(n : Num)")] } else { [ge] }
    let mk = cminorgen_fact(g, "cminorgen_match_cont")
    let k = @basics.strip_comb(@kernel.concl(mk)).1.unsafe_nth(0)
    let mut result = @bool.specl(@list.List(args), thm("cminorgen_" + name))
    for h in [mk, @kernel.refl(k), cminorgen_fact(g, "cminorgen_transl_funbody"),
      cminorgen_fact(g, "mem_inject"), cminorgen_fact(g, "cminorgen_match_callstack")] {
      result = @drule.match_mp(result)(h)
    }
    cminorgen_translation(cminorgen_fact(g, "cminorgen_transl_stmt"), 0, (_, _) =>
      seq([@tactics.disj1_tac, @tactics.accept_tac(result)]))(g)
  }
}

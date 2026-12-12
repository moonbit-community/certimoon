// CompCert v3.18, Cminorgenproof.v, control flow through switch blocks.
// See cminorgen.mbt for the license. One sequence and one block are
// inserted per case, with a final skip after the default block.

///|
let cminorgen_switch_args : String = (
  #|∀ tge : Cminor_genv, ∀ tf : Cminor_function, ∀ sp : Val, ∀ te : Cminor_env, ∀ tm : Mem,
)

///|
let cminorgen_label_args : String = "∀ ce : Cminorgen_compilenv, ∀ xe : Cminorgen_exit_env, "

///|
fn cminorgen_switch_state(stmt : String, k : String) -> String {
  "Cminor_State(tf, \{stmt}, \{k}, sp, te, tm)"
}

///|
fn define_cminorgen_label_cont() -> Unit raise {
  let env = cminorgen_label_args
  relation("cminorgen_transl_lblstmt_cont",
    "(Cminorgen_compilenv, Cminorgen_exit_env, Csharpminor_lbl_stmt, Cminor_cont, Cminor_cont) -> Bool", [
      env + (
        #|∀ k : Cminor_cont,
        #|cminorgen_transl_lblstmt_cont(ce, xe, Csharpminor_LSnil, k, Cminor_Kblock(Cminor_Kseq(Cminor_Sskip, k)))
      ),
      env + (
        #|∀ c : Option[Int], ∀ s : Csharpminor_stmt, ∀ ls : Csharpminor_lbl_stmt,
        #|∀ k : Cminor_cont, ∀ ts : Cminor_stmt, ∀ k' : Cminor_cont,
        #|cminorgen_transl_stmt(ce, cminorgen_switch_env(Csharpminor_LScons(c, s, ls), xe), s) == OK(ts) &&
        #|cminorgen_transl_lblstmt_cont(ce, xe, ls, k, k') →
        #|cminorgen_transl_lblstmt_cont(ce, xe, Csharpminor_LScons(c, s, ls), k, Cminor_Kblock(Cminor_Kseq(ts, k')))
      ),
    ])
}

///|
/// The same two Cminor steps are used at every level of the switch.
/// Name their composition to keep the structural inductions small.
fn prove_cminorgen_switch_steps() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let env = cminorgen_switch_args + "∀ ts : Cminor_stmt, ∀ k : Cminor_cont, "
  let state = cminorgen_switch_state
  let steps = @bool.conjuncts_rule(thm("cminor_step_rules")).to_array()
  let wrap = "Cminor_Kblock(Cminor_Kseq(ts, k))"
  let seq_k = "Cminor_Kseq(ts, k)"
  let block = "Cminor_Sblock(body)"
  let e0 = tm("e0")
  for (action, extra, kind, start, mid, finish, a, b) in [
    ("enter", "∀ body : Cminor_stmt, ", "plus", state("Cminor_Sseq(\{block}, ts)", "k"),
      state(block, seq_k), state("body", wrap), 8, 11),
    ("leave", "", "plus", state("Cminor_Sexit(0)", wrap),
      state("Cminor_Sskip", seq_k), state("ts", "k"), 13, 0),
    ("next", "∀ n : Num, ", "star", state("Cminor_Sexit(SUC(n))", wrap),
      state("Cminor_Sexit(n)", seq_k), state("Cminor_Sexit(n)", "k"), 14, 12),
  ] {
    let compose = thm("smallstep_" + kind + "_two")
    let mid = tm(mid)
    lemma("cminorgen_switch_" + action,
      env + extra + "smallstep_\{kind}(cminor_step, tge, \{start}, e0, \{finish})",
      seq([gens, g => {
        let (_, args) = @basics.strip_comb(g.1)
        let apply = @bool.ispecl(@list.List([
          tm("cminor_step"), args.unsafe_nth(1), args.unsafe_nth(2), e0, mid, e0, args.unsafe_nth(4), e0,
        ]), compose)
        @tactics.thenl(cminorgen_premises(apply), @list.List([
          seq([rw([thm("e0")]), @tactics.match_accept_tac(steps[a])]),
          seq([rw([thm("e0")]), @tactics.match_accept_tac(steps[b])]),
          rw([thm("e0"), thm("eapp"), @lists.thm("APPEND")]),
        ]))(g)
      }]))
  }
}

///|
fn cminorgen_silent_trans(kind : String) -> @kernel.Thm raise {
  let run = (x : String, y : String) => "smallstep_\{kind}(cminor_step, tge, \{x}, e0, \{y})"
  @tactics.prove(@common.tm(
    "∀ tge : Cminor_genv, ∀ s1 : Cminor_state, ∀ s2 : Cminor_state, ∀ s3 : Cminor_state, " +
    run("s1", "s2") + " → " + run("s2", "s3") + " → " + run("s1", "s3")),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), cminorgen_intros(2, h => {
        let chain = cminorgen_apply("smallstep_" + kind + "_trans", h)
        seq([@tactics.match_mp_tac(chain), rw([thm("e0"), thm("eapp"), @lists.thm("APPEND")])])
      }),
    ]))
}

///|
fn prove_cminorgen_switch_descent() -> Unit raise {
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let (nil, cons) = @bool.conj_pair(thm("cminorgen_transl_lblstmt_cont_rules"))
  let env = thm("cminorgen_switch_env")
  let tr = thm("cminorgen_transl_lblstmt")
  let state = cminorgen_switch_state
  let enter = thm("cminorgen_switch_enter")
  let trans = cminorgen_silent_trans("plus")
  let rule = @simp.rewrite_rule(@list.List([env]))(cons)
  let base = seq([
    rw([tr, @ind_types.injectivity("res")]), strip, subst_vars(), op_meson([nil, enter]),
  ])
  let step = seq([
    gens, @tactics.disch_then(ih => seq([
      gens, rw([env, tr]), @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)),
      @tactics.disch_then(h => cminorgen_binds(1, h, (xs, rest) =>
        @tactics.choose_then(result => {
          let (tail, run) = @bool.conj_pair(result)
          let apply = @drule.match_mp(rule)(@bool.conj(xs[0], tail))
          let cont = @bool.ispec(@common.tm("(c : Option[Int])"), apply)
          seq([
            @tactics.exists_tac(@kernel.rand(@kernel.concl(cont))),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              @tactics.accept_tac(cont), seq([gens, op_meson([run, enter, trans])]),
            ])),
          ])
        })(@drule.match_mp(ih)(rest)))),
    ])),
  ])
  lemma("cminorgen_switch_descent",
    cminorgen_label_args + (
      $|∀ k : Cminor_cont, ∀ ls : Csharpminor_lbl_stmt, ∀ body : Cminor_stmt, ∀ ts : Cminor_stmt,
      $|cminorgen_transl_lblstmt(ce, cminorgen_switch_env(ls, xe), ls, body) == OK(ts) →
      $|(∃ k' : Cminor_cont, cminorgen_transl_lblstmt_cont(ce, xe, ls, k, k') &&
      $| (\{cminorgen_switch_args}smallstep_plus(cminor_step, tge, \{state("ts", "k")}, e0, \{state("body", "k'")})))
    ),
    seq([
      gen, gen, gen, @tactics.match_mp_tac(thm("cminorgen_labels_induct")),
      @tactics.thenl(@tactics.conj_tac, @list.List([stage("default", base), stage("case", step)])),
    ]))
}

///|
fn prove_cminorgen_switch_match_cont() -> Unit raise {
  let cont = @bool.conjuncts_rule(thm("cminorgen_match_cont_rules")).to_array()
  let env = thm("cminorgen_switch_env")
  let stmts = thm("csharpminor_seq_of_lbl_stmt")
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  lemma("cminorgen_switch_match_cont",
    cminorgen_label_args + (
      #|∀ ls : Csharpminor_lbl_stmt, ∀ tk : Cminor_cont, ∀ tk' : Cminor_cont,
      #|cminorgen_transl_lblstmt_cont(ce, xe, ls, tk, tk') →
      #| (∀ k : Csharpminor_cont, ∀ cs : Cminorgen_callstack, cminorgen_match_cont(k, tk, ce, xe, cs) →
      #|  cminorgen_match_cont(Csharpminor_Kseq(csharpminor_seq_of_lbl_stmt(ls), k), tk',
      #|    ce, CONS(F, cminorgen_switch_env(ls, xe)), cs))
    ),
    seq([
      @tactics.match_mp_tac(thm("cminorgen_transl_lblstmt_cont_induct")), rw([env, stmts]),
      @tactics.thenl(@tactics.conj_tac, @list.List([1, 2].map(i => seq([
        strip, @tactics.match_mp_tac(cont[4]), @tactics.match_mp_tac(cont[i]),
        rw([thm("cminorgen_transl_stmt")]), op_meson([]),
      ])))),
    ]))
}

///|
fn prove_cminorgen_switch_ascent() -> Unit raise {
  let state = cminorgen_switch_state
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let jump = thm("cminorgen_switch_next")
  let trans = cminorgen_silent_trans("star")
  let cases = thm("cminorgen_transl_lblstmt_cont_cases")
  let step = seq([
    gens, @tactics.disch_then(ih => seq([
      gens, @tactics.disch_then(h => {
        let tail = @simp.once_rewrite_rule(@list.List([cases]))(h)
        seq([
          @tactics.mp_tac(tail),
          rw([@ind_types.distinctness("csharpminor_lbl_stmt"), @ind_types.injectivity("csharpminor_lbl_stmt")]),
          @tactics.assume_tac(ih), strip, subst_vars(),
          op_meson([jump, trans]),
        ])
      }),
    ])),
  ])
  lemma("cminorgen_switch_ascent",
    cminorgen_switch_args + cminorgen_label_args + (
      $|∀ ls : Csharpminor_lbl_stmt, ∀ n : Num, ∀ rest : Csharpminor_lbl_stmt, cminorgen_lbl_stmt_tail(ls, n, rest) →
      $| (∀ k : Cminor_cont, ∀ k1 : Cminor_cont, cminorgen_transl_lblstmt_cont(ce, xe, ls, k, k1) →
      $|  (∃ k2 : Cminor_cont, smallstep_star(cminor_step, tge, \{state("Cminor_Sexit(n)", "k1")}, e0,
      $|     \{state("Cminor_Sexit(0)", "k2")}) && cminorgen_transl_lblstmt_cont(ce, xe, rest, k, k2)))
    ),
    seq([
      @tactics.replicate_tac(7, @tactics.gen_tac),
      @tactics.match_mp_tac(thm("cminorgen_lbl_stmt_tail_induct")),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([strip, op_meson([thm("smallstep_star_refl")])]), stage("ascent", step),
      ])),
    ]))
}

///|
/// Once dispatch has selected a suffix, its continuation alone tells
/// us which state to enter. The original switch body is no longer needed.
fn prove_cminorgen_switch_match_states() -> Unit raise {
  let states = @bool.conjuncts_rule(thm("cminorgen_match_states_rules")).to_array()
  let induct = @ind_defs.derive_strong_induction(
    (thm("cminorgen_transl_lblstmt_cont_rules"), thm("cminorgen_transl_lblstmt_cont_induct")))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let env = thm("cminorgen_switch_env")
  let stmts = thm("csharpminor_seq_of_lbl_stmt")
  let leave = thm("cminorgen_switch_leave")
  let skip = @tactics.prove(@common.tm(cminorgen_label_args +
    "cminorgen_transl_stmt(ce, xe, Csharpminor_Sskip) == OK(Cminor_Sskip)"), rw([thm("cminorgen_transl_stmt")]))
  fn finish(
    h : Array[@kernel.Thm],
    i : Int,
    tr : @kernel.Thm,
    cont : @kernel.Thm,
  ) -> @tactics.Tactic raise {
    let facts = @bool.conj(h[0], @bool.conj(tr, @bool.conj(h[1], @bool.conj(h[2], cont))))
    let matched = @drule.match_mp(states[i])(facts)
    seq([
      @tactics.exists_tac(@kernel.rand(@kernel.concl(matched))), rw([stmts]),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        @tactics.match_accept_tac(leave), @tactics.accept_tac(matched),
      ])),
    ])
  }
  let base = seq([
    gens, cminorgen_intros(4, h => {
      let args = @basics.strip_comb(@kernel.concl(h[3])).1
      let tr = @bool.specl(@list.List([args.unsafe_nth(2), args.unsafe_nth(3)]), skip)
      finish(h, 0, tr, h[3])
    }),
  ])
  let step = seq([
    gens, @tactics.disch_then(h => {
      let cases = @bool.conjuncts_rule(h).to_array()
      let tr = @simp.rewrite_rule(@list.List([env]))(cases[0])
      seq([gens, cminorgen_intros(4, pre => {
        let cont = cminorgen_apply("cminorgen_switch_match_cont", [cases[1], pre[3]])
        finish(pre, 1, tr, cont)
      })])
    }),
  ])
  lemma("cminorgen_switch_match_states",
    cminorgen_label_args + (
      $|∀ ls : Csharpminor_lbl_stmt, ∀ tk : Cminor_cont, ∀ tk' : Cminor_cont,
      $|cminorgen_transl_lblstmt_cont(ce, xe, ls, tk, tk') →
      $| (∀ tge : Cminor_genv, \{cminorgen_stack_args}
      $|  ∀ func : Csharpminor_function, ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env,
      $|  ∀ le : Csharpminor_temp_env, ∀ tf : Cminor_function, ∀ sp : Positive, ∀ te : Cminor_env,
      $|  ∀ lo : Positive, ∀ hi : Positive, ∀ cs : Cminorgen_callstack, ∀ sz : Int,
      $|  cminorgen_transl_funbody(ce, sz, func) == OK(tf) → mem_inject(f, m, tm) →
      $|  cminorgen_match_callstack(ge, f, m, tm, CONS(\{cminorgen_frame_term}, cs), mem_nextblock(m), mem_nextblock(tm)) →
      $|  cminorgen_match_cont(k, tk, ce, xe, cs) →
      $|  (∃ r : Cminor_state,
      $|    smallstep_plus(cminor_step, tge, Cminor_State(tf, Cminor_Sexit(0), tk', Vptr(sp, integers_zero), te, tm), e0, r) &&
      $|    cminorgen_match_states(ge, Csharpminor_State(func, csharpminor_seq_of_lbl_stmt(ls), k, e, le, m), r)))
    ),
    seq([
      @tactics.match_mp_tac(induct),
      @tactics.thenl(@tactics.conj_tac, @list.List([stage("default", base), stage("case", step)])),
    ]))
}

///|
fn prove_cminorgen_label_suffix() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let tr = (ls : String, body : String, dest : String) =>
    "cminorgen_transl_lblstmt(ce, cminorgen_switch_env(\{ls}, xe), \{ls}, \{body}) == OK(\{dest})"
  lemma("cminorgen_transl_lblstmt_suffix",
    cminorgen_label_args + (
      $|∀ ls : Csharpminor_lbl_stmt, ∀ n : Num, ∀ rest : Csharpminor_lbl_stmt, cminorgen_lbl_stmt_tail(ls, n, rest) →
      $| (∀ body : Cminor_stmt, ∀ ts : Cminor_stmt, \{tr("ls", "body", "ts")} →
      $|   (∃ body' : Cminor_stmt, ∃ ts' : Cminor_stmt, \{tr("rest", "body'", "ts'")}))
    ),
    seq([
      @tactics.replicate_tac(2, @tactics.gen_tac), @tactics.match_mp_tac(thm("cminorgen_lbl_stmt_tail_induct")),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([strip, op_meson([])]),
        seq([gens, @tactics.disch_then(ih => seq([
          gens, rw([thm("cminorgen_switch_env"), thm("cminorgen_transl_lblstmt")]),
          @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)),
          @tactics.disch_then(h => cminorgen_binds(1, h, (_, rest) => @tactics.accept_tac(@drule.match_mp(ih)(rest)))),
        ]))]),
      ])),
    ]))
}

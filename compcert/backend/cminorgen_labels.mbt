// CompCert v3.18, Cminorgenproof.v, preservation of label lookup.
// See cminorgen.mbt for the license. A label hit carries the translated
// statement, its exit environment and the matching continuation. Both
// searches try the second arm only if the first one missed.

///|
let cminorgen_label_source : String = "Option[(Csharpminor_stmt, Csharpminor_cont)]"

///|
let cminorgen_label_target : String = "Option[(Cminor_stmt, Cminor_cont)]"

///|
let cminorgen_lookup_args : String = "∀ lbl : Positive, ∀ ce : Cminorgen_compilenv, ∀ cs : Cminorgen_callstack, "

///|
fn cminorgen_or_else(x : String, y : String) -> String {
  "(match \{x} { SOME(sk) => SOME(sk); NONE => \{y} })"
}

///|
fn define_cminorgen_match_label() -> Unit raise {
  let src = cminorgen_label_source
  let dst = cminorgen_label_target
  let first = cminorgen_or_else
  relation("cminorgen_match_label", "(Cminorgen_compilenv, Cminorgen_callstack, \{src}, \{dst}) -> Bool", [
    "∀ ce : Cminorgen_compilenv, ∀ cs : Cminorgen_callstack, cminorgen_match_label(ce, cs, NONE, NONE)",
    cminorgen_cont_args + (
      #|∀ s : Csharpminor_stmt, ∀ ts : Cminor_stmt,
      #|cminorgen_transl_stmt(ce, xe, s) == OK(ts) && cminorgen_match_cont(k, tk, ce, xe, cs) →
      #|cminorgen_match_label(ce, cs, SOME((s, k)), SOME((ts, tk)))
    ),
  ])
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let match_conv = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let hit = @bool.conjunct2(thm("cminorgen_match_label_rules"))
  lemma("cminorgen_match_label_choice",
    (
      $|∀ ce : Cminorgen_compilenv, ∀ cs : Cminorgen_callstack, ∀ x : \{src}, ∀ tx : \{dst},
      $|cminorgen_match_label(ce, cs, x, tx) →
      $| (∀ y : \{src}, ∀ ty : \{dst}, cminorgen_match_label(ce, cs, y, ty) →
      $|  cminorgen_match_label(ce, cs, \{first("x", "y")}, \{first("tx", "ty")}))
    ),
    seq([
      @tactics.match_mp_tac(thm("cminorgen_match_label_induct")), match_conv, rw([]),
      @tactics.repeat_tac(@tactics.strip_tac), op_meson([hit]),
    ]))
  lemma("cminorgen_label_choice_assoc",
    "∀ x : \{dst}, ∀ y : \{dst}, ∀ z : \{dst}, " +
    first(first("x", "y"), "z") + " == " + first("x", first("y", "z")),
    seq([gens, cases_on("x", dst, "option"), match_conv, rw([])]))
}

///|
fn cminorgen_find_child(ih : @kernel.Thm, tr : @kernel.Thm, cont : @kernel.Thm) -> @kernel.Thm raise {
  @drule.match_mp(@drule.match_mp(ih)(tr))(cont)
}

///|
/// For a case list, factor lookup into a search of the inserted body
/// and a fallback covering the cases. This also handles jumps directly
/// into a nested switch, without executing its discriminant.
fn prove_cminorgen_find_label() -> Unit raise {
  let stmts = (
    #|∀ s : Csharpminor_stmt, ∀ k : Csharpminor_cont, ∀ xe : Cminorgen_exit_env, ∀ ts : Cminor_stmt, ∀ tk : Cminor_cont,
    #|cminorgen_transl_stmt(ce, xe, s) == OK(ts) → cminorgen_match_cont(k, tk, ce, xe, cs) →
    #|cminorgen_match_label(ce, cs, csharpminor_find_label(lbl, s, k), cminor_find_label(lbl, ts, tk))
  )
  let labels = (
    $|∀ ls : Csharpminor_lbl_stmt, ∀ xe : Cminorgen_exit_env, ∀ body : Cminor_stmt, ∀ k : Csharpminor_cont,
    $|∀ ts : Cminor_stmt, ∀ tk : Cminor_cont,
    $|cminorgen_transl_lblstmt(ce, cminorgen_switch_env(ls, xe), ls, body) == OK(ts) →
    $|cminorgen_match_cont(k, tk, ce, xe, cs) →
    $|(∃ tk1 : Cminor_cont, ∃ hits : \{cminorgen_label_target},
    $|  cminorgen_transl_lblstmt_cont(ce, xe, ls, tk, tk1) &&
    $|  cminorgen_match_label(ce, cs, csharpminor_find_label_ls(lbl, ls, k), hits) &&
    $|  cminor_find_label(lbl, ts, tk) == \{cminorgen_or_else("cminor_find_label(lbl, body, tk1)", "hits")})
  )
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let tr = thm("cminorgen_transl_stmt")
  let ok = @ind_types.injectivity("res")
  let src = thm("csharpminor_find_label")
  let dst = thm("cminor_find_label")
  let cont = @bool.conjuncts_rule(thm("cminorgen_match_cont_rules")).to_array()
  let (miss, hit) = @bool.conj_pair(thm("cminorgen_match_label_rules"))
  let choose = (a : @kernel.Thm, b : @kernel.Thm) => cminorgen_apply("cminorgen_match_label_choice", [a, b])
  let match_conv = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let output = (result : @kernel.Thm) => @equal.sym(@simp.rewrite_rule(@list.List([ok]))(result))
  fn leaf(n : Int) -> @tactics.Tactic raise {
    seq([
      gens, rw([tr]), @tactics.disch_then(h => cminorgen_binds(n, h, (_, res) =>
        rw([output(res), src, dst, miss]))),
    ])
  }
  let ret = seq([
    gens, cases_on("a", "Option[Csharpminor_expr]", "option"), rw([tr]), match_conv,
    @tactics.disch_then(h => {
      let res = @simp.rewrite_rule(@list.List([ok]))(h)
      if @kernel.concl(res) == @kernel.concl(h) {
        cminorgen_binds(1, h, (_, eq) => rw([output(eq), src, dst, miss]))
      } else {
        rw([@equal.sym(res), src, dst, miss])
      }
    }),
  ])
  fn branch(n : Int) -> @tactics.Tactic {
    seq([
      gens, @tactics.disch_then(h => {
        let (left, right) = @bool.conj_pair(h)
        seq([gens, cminorgen_intros(2, pre => {
          let translated = @simp.rewrite_rule(@list.List([tr]))(pre[0])
          cminorgen_binds(n, translated, (xs, result) => {
            let mk = if n == 2 { @drule.match_mp(cont[1])(@bool.conj(xs[1], pre[1])) } else { pre[1] }
            let first = cminorgen_find_child(left, xs[n - 2], mk)
            let second = cminorgen_find_child(right, xs[n - 1], pre[1])
            seq([rw([output(result), src, dst]), @tactics.accept_tac(choose(first, second))])
          })
        })])
      }),
    ])
  }
  fn nested(kind : String) -> @tactics.Tactic {
    seq([
      gens, @tactics.disch_then(ih => seq([
        gens, cminorgen_intros(2, pre => {
          let translated = @simp.rewrite_rule(@list.List([tr]))(pre[0])
          cminorgen_binds(1, translated, (xs, result) => {
            if kind == "switch" {
              return @tactics.choose_then(h => @tactics.choose_then(pair => {
                let (matched, eq) = @bool.conj_pair(@bool.conjunct2(pair))
                seq([rw([src, eq, dst]), match_conv, @tactics.accept_tac(matched)])
              })(h))(cminorgen_find_child(ih, result, pre[1]))
            }
            let eq = output(result)
            let child = (mk : @kernel.Thm) => @tactics.accept_tac(cminorgen_find_child(ih, xs[0], mk))
            let reduce = rw([eq, src, dst])
            match kind {
              "loop" => seq([reduce, child(@drule.match_mp(cont[1])(@bool.conj(@simp.rewrite_rule(@list.List([eq]))(pre[0]), pre[1])))])
              "block" => seq([reduce, child(@drule.match_mp(cont[3])(pre[1]))])
              _ => seq([reduce, @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([])),
                stage("after label comparison", op_meson([@drule.match_mp(hit)(@bool.conj(xs[0], pre[1])),
                  cminorgen_find_child(ih, xs[0], pre[1])])),
              ])
            }
          })
        }),
      ])),
    ])
  }
  let env = thm("cminorgen_switch_env")
  let tr_labels = thm("cminorgen_transl_lblstmt")
  let find_ls = thm("csharpminor_find_label_ls")
  let (nil, cons) = @bool.conj_pair(thm("cminorgen_transl_lblstmt_cont_rules"))
  let empty = seq([
    gens, rw([tr_labels, ok, find_ls]), @tactics.repeat_tac(@tactics.strip_tac), subst_vars(),
    @tactics.exists_tac(@common.tm("Cminor_Kblock(Cminor_Kseq(Cminor_Sskip, (tk : Cminor_cont)))")),
    @tactics.exists_tac(@common.tm("(NONE : \{cminorgen_label_target})")), rw([nil, miss, dst]),
  ])
  let step = seq([
    gens, @tactics.disch_then(h => {
      let (left, right) = @bool.conj_pair(h)
      seq([
        gens, rw([env, tr_labels]),
        cminorgen_intros(2, pre => {
          let tr = @equal.conv_rule(@equal.depth_conv(@ind_types.match_conv), pre[0])
          cminorgen_binds(1, tr, (xs, rest) =>
          @tactics.choose_then(k => @tactics.choose_then(pair => {
            let facts = @bool.conjuncts_rule(pair).to_array()
            let mk = cminorgen_apply("cminorgen_switch_match_cont", [facts[0], pre[1]])
            let head = cminorgen_find_child(left, xs[0], mk)
            let result = choose(head, facts[1])
            let rule = @simp.rewrite_rule(@list.List([env]))(cons)
            let built = @drule.match_mp(rule)(@bool.conj(xs[0], facts[0]))
            let wrap = @bool.ispec(@common.tm("(a0 : Option[Int])"), built)
            seq([
              @tactics.exists_tac(@kernel.rand(@kernel.concl(wrap))),
              @tactics.exists_tac(@kernel.rand(@kernel.concl(result))),
              rw([wrap, find_ls, result, facts[2], dst, thm("cminorgen_label_choice_assoc")]),
            ])
          })(k))(cminorgen_find_child(right, rest, pre[1])))
        }),
      ])
    }),
  ])
  lemma("cminorgen_transl_find_label_mutual",
    cminorgen_lookup_args + "(" + stmts + ") && (" + labels + ")",
    seq([
      gens, @tactics.match_mp_tac(thm("csharpminor_stmt_induct")),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
        leaf(0), leaf(1), leaf(2), leaf(2), leaf(1),
        stage("seq", branch(2)), stage("if", branch(3)), stage("loop", nested("loop")),
        stage("block", nested("block")), leaf(0), stage("switch", nested("switch")),
        stage("return", ret), stage("label", nested("label")), leaf(0),
        stage("empty case list", empty), stage("case list", step),
      ])),
    ]))
  for i, part in [stmts, labels] {
    let name = if i == 0 { "cminorgen_transl_find_label" } else { "cminorgen_transl_lblstmt_find_label" }
    let args = ["(lbl : Positive)", "(ce : Cminorgen_compilenv)", "(cs : Cminorgen_callstack)"].map(@common.tm)
    let pair = @bool.specl(@list.List(args), thm("cminorgen_transl_find_label_mutual"))
    let proof = if i == 0 { @bool.conjunct1(pair) } else { @bool.conjunct2(pair) }
    lemma(name, cminorgen_lookup_args + part, seq([@tactics.replicate_tac(3, @tactics.gen_tac), @tactics.accept_tac(proof)]))
  }
}

///|
fn prove_cminorgen_find_label_body() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let find = @bool.ispec(@common.tm("(lbl : Positive)"), thm("cminorgen_transl_find_label"))
  lemma("cminorgen_transl_find_label_body",
    cminorgen_cont_args + (
      #|∀ sz : Int, ∀ func : Csharpminor_function, ∀ tf : Cminor_function,
      #|∀ lbl : Positive, ∀ s' : Csharpminor_stmt, ∀ k' : Csharpminor_cont,
      #|cminorgen_transl_funbody(ce, sz, func) == OK(tf) → cminorgen_match_cont(k, tk, ce, xe, cs) →
      #|csharpminor_find_label(lbl, csharpminor_fn_body(func), csharpminor_call_cont(k)) == SOME((s', k')) →
      #| (∃ ts' : Cminor_stmt, ∃ tk' : Cminor_cont, ∃ xe' : Cminorgen_exit_env,
      #|   cminor_find_label(lbl, cminor_fn_body(tf), cminor_call_cont(tk)) == SOME((ts', tk')) &&
      #|   cminorgen_transl_stmt(ce, xe', s') == OK(ts') && cminorgen_match_cont(k', tk', ce, xe', cs))
    ),
    seq([
      gens, rw([thm("cminorgen_transl_funbody")]), cminorgen_intros(3, h =>
        cminorgen_binds(1, h[0], (xs, res) => {
          let eq = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(res)
          let cont = cminorgen_apply("cminorgen_match_call_cont", [h[1]])
          let matched = cminorgen_find_child(find, xs[0], cont)
          let hit = @simp.rewrite_rule(@list.List([h[2], thm("cminorgen_match_label_cases")]))(matched)
          seq([
            rw([@equal.sym(eq), thm("cminor_fn_body")]), @tactics.mp_tac(hit),
            rw([@ind_types.distinctness("option"), @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]),
            strip, subst_vars(), op_meson([]),
          ])
        })),
    ]))
}

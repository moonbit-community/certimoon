// CompCert v3.18, Selectionproof.v, find_label_commut.
// See selection.mbt for the license. A hit records a successful
// translation for some approximate continuation, and matching runtime
// continuations. A miss must be a miss on both sides.

///|
fn prove_selection_stmt_nolabel() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let find = thm("cminorsel_find_label")
  let ctx = "∀ reloc : (Positive) -> Bool, ∀ size : Bool, ∀ dm : \{selection_defmap}, "
  let args = "∀ sg : Signature, ∀ fn1 : Cminor_expr, ∀ al : List[Cminor_expr], "
  let lookup = "∀ lbl : Positive, ∀ k : Cminorsel_cont, cminorsel_find_label(lbl, "
  let classify = @common.tm(
    "selection_classify_call((dm : \{selection_defmap}), (fn1 : Cminor_expr))")
  let split = @tactics.struct_cases_tac(@bool.ispec(classify, @ind_types.cases("selection_call_kind")))
  lemma("selection_sel_call_nolabel", ctx + "∀ dst : Option[Positive], " + args + lookup +
    "selection_sel_call(reloc, size, dm, dst, sg, fn1, al), k) == NONE", seq([
      gens, rw([thm("selection_sel_call")]), split, rw([find, thm("selection_sel_builtin_nolabel")]),
    ]))
  lemma("selection_sel_tailcall_nolabel", ctx + args + lookup +
    "selection_sel_tailcall(reloc, size, dm, sg, fn1, al), k) == NONE", seq([
      gens, rw([thm("selection_sel_tailcall")]), split, rw([find]),
    ]))
  lemma("selection_switch_stmt_nolabel", (
    $|∀ compile : \{selection_switch_compiler}, ∀ long : Bool, ∀ a : Cminorsel_expr,
    #|∀ tbl : Switch_table, ∀ dfl : Num, ∀ ts : Cminorsel_stmt,
    #|selection_switch_stmt(compile, long, a, tbl, dfl) == OK(ts) → selection_target_nolabel(ts)
  ), seq([
    gens, @class.bool_cases_tac(@common.tm("(long : Bool)")), rw([thm("selection_switch_stmt")]),
    @class.cond_cases_tac, rw([@ind_types.distinctness("res"), @ind_types.injectivity("res")]),
    @tactics.disch_then(eq => rw([@equal.sym(eq), thm("selection_target_nolabel"), find])),
  ]))
}

///|
let selection_label_params : String = selection_stmt_params + "∀ p : Cminor_program, "

///|
fn define_selection_match_label() -> Unit raise {
  let src = "Option[(Cminor_stmt, Cminor_cont)]"
  let dst = "Option[(Cminorsel_stmt, Cminorsel_cont)]"
  let opts = "(Positive) -> Bool, Bool, \{selection_if_heuristic}, \{selection_switch_compiler}"
  let ctx = selection_cont_args
  let before = "selection_match_label(\{ctx}, "
  relation("selection_match_label",
    "(\{opts}, \{selection_defmap}, Ptree_tree[Unit], \{cmty_te}, Cminor_program, \{src}, \{dst}) -> Bool", [
      selection_label_params + before + "NONE, NONE)",
      selection_cont_params + (
        #|∀ s : Cminor_stmt, ∀ kont : Cminorsel_stmt, ∀ ts : Cminorsel_stmt,
        $|selection_sel_stmt(\{selection_stmt_args}, s, kont) == OK(ts) && \{selection_cont} →
        $|  \{before}SOME((s, k)), SOME((ts, tk)))
      ),
    ])
  let hit = @bool.conjunct2(thm("selection_match_label_rules"))
  let first = cminorgen_or_else
  lemma("selection_match_label_choice", selection_label_params + (
    $|∀ x : \{src}, ∀ tx : \{dst}, \{before}x, tx) →
    $|  (∀ y : \{src}, ∀ ty : \{dst}, \{before}y, ty) →
    $|    \{before}\{first("x", "y")}, \{first("tx", "ty")}))
  ), seq([
    @tactics.match_mp_tac(thm("selection_match_label_induct")),
    @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)), rw([]),
    @tactics.repeat_tac(@tactics.strip_tac), op_meson([hit]),
  ]))
  lemma("selection_match_label_hit", selection_label_params + (
    $|∀ s : Cminor_stmt, ∀ k : Cminor_cont, ∀ tx : \{dst},
    $|\{before}SOME((s, k)), tx) →
    #|  (∃ ts : Cminorsel_stmt, ∃ tk : Cminorsel_cont, ∃ kont : Cminorsel_stmt,
    $|   tx == SOME((ts, tk)) && selection_sel_stmt(\{selection_stmt_args}, s, kont) == OK(ts) && \{selection_cont})
  ), seq([
    @tactics.repeat_tac(@tactics.gen_tac), rw([thm("selection_match_label_cases"),
      @ind_types.distinctness("option"), @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]),
    @tactics.strip_tac, subst_vars(), op_meson([]),
  ]))
}

///|
fn prove_selection_find_label() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let tr = thm("selection_sel_stmt")
  let src = thm("cminor_find_label")
  let dst = thm("cminorsel_find_label")
  let ok = @ind_types.injectivity("res")
  let cont = @bool.conjuncts_rule(thm("selection_match_cont_rules")).to_array()
  let (miss, hit) = @bool.conj_pair(thm("selection_match_label_rules"))
  let output = (h : @kernel.Thm) => @equal.sym(@simp.rewrite_rule(@list.List([ok]))(h))
  let child = cminorgen_find_child
  let leaf = seq([
    gens, rw([tr, ok]), @tactics.disch_then(eq =>
      rw([@equal.sym(eq), src, dst, thm("selection_store"), thm("selection_sel_call_nolabel"),
        thm("selection_sel_tailcall_nolabel"), thm("selection_sel_builtin_nolabel"), miss])),
  ])
  let switch_case = seq([
    gens, rw([tr]), @tactics.disch_then(h => {
      let absent = @drule.match_mp(thm("selection_switch_stmt_nolabel"))(h)
      rw([src, @simp.rewrite_rule(@list.List([thm("selection_target_nolabel")]))(absent), miss])
    }),
  ])
  // The left arm of a sequence is translated last and runs with the
  // right arm pushed on the continuation. An ordinary if pushes neither.
  fn branch(is_seq : Bool) -> @tactics.Tactic {
    seq([gens, @tactics.disch_then(ih => {
      let (left, right) = @bool.conj_pair(ih)
      seq([gens, rw([tr]), cminorgen_intros(2, pre => {
        let compile = (eq : @kernel.Thm) => cminorgen_binds(2, eq, (xs, result) => {
          let (a, b) = if is_seq { (xs[1], xs[0]) } else { (xs[0], xs[1]) }
          let k = if is_seq { @drule.match_mp(cont[0])(@bool.conj(b, pre[1])) } else { pre[1] }
          let both = cminorgen_apply("selection_match_label_choice", [
            child(left, a, k), child(right, b, pre[1]),
          ])
          seq([rw([output(result), src, dst]), @tactics.accept_tac(both)])
        })
        if is_seq { return compile(pre[0]) }
        // A successful conversion eliminates both branches. Its safety
        // checks ensure neither branch contains a possible jump target.
        let expr = @kernel.dest_eq(@kernel.concl(pre[0])).0
        let choice = @basics.strip_comb(expr).1.to_array()[0]
        let reduce = (h : @kernel.Thm) => @simp.rewrite_rule(@list.List([h]))(pre[0])
        @tactics.disj_cases_then2(
          h => compile(reduce(h)),
          @tactics.choose_then(h => {
            let none = @drule.match_mp(thm("selection_if_conversion_nolabel"))(h)
            let expand = @simp.rewrite_rule(@list.List([thm("selection_nolabel"), thm("selection_target_nolabel")]))
            rw([src, output(reduce(h)), expand(none), miss])
          }),
        )(@bool.ispec(choice, @ind_types.cases("option")))
      })])
    })])
  }
  fn nested(kind : String) -> @tactics.Tactic {
    seq([gens, @tactics.disch_then(ih => seq([
      gens, cminorgen_intros(2, pre => {
        let translated = @simp.rewrite_rule(@list.List([tr]))(pre[0])
        cminorgen_binds(1, translated, (xs, result) => {
          let eq = output(result)
          let run = (k : @kernel.Thm) => @tactics.accept_tac(child(ih, xs[0], k))
          let reduce = rw([eq, src, dst])
          match kind {
            "loop" => {
              let loop_eq = @simp.rewrite_rule(@list.List([eq]))(pre[0])
              seq([reduce, run(@drule.match_mp(cont[0])(@bool.conj(loop_eq, pre[1])))])
            }
            "block" => seq([reduce, run(@drule.match_mp(cont[1])(pre[1]))])
            _ => seq([
              reduce, @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([])),
              op_meson([@drule.match_mp(hit)(@bool.conj(xs[0], pre[1])), child(ih, xs[0], pre[1])]),
            ])
          }
        })
      }),
    ]))])
  }
  lemma("selection_find_label_commut", selection_label_params + (
    #|∀ lbl : Positive, ∀ s : Cminor_stmt, ∀ kont : Cminorsel_stmt, ∀ ts : Cminorsel_stmt,
    #|∀ k : Cminor_cont, ∀ tk : Cminorsel_cont,
    $|selection_sel_stmt(\{selection_stmt_args}, s, kont) == OK(ts) → \{selection_cont} →
    $|  selection_match_label(\{selection_cont_args}, cminor_find_label(lbl, s, k), cminorsel_find_label(lbl, ts, tk))
  ), seq([
    @tactics.replicate_tac(9, @tactics.gen_tac), @tactics.match_mp_tac(thm("cminor_stmt_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
      leaf, leaf, leaf, leaf, leaf, leaf,
      stage("sequence", branch(true)), stage("if", branch(false)), stage("loop", nested("loop")),
      stage("block", nested("block")), leaf, stage("switch", switch_case), leaf,
      stage("label", nested("label")), leaf,
    ])),
  ]))
}

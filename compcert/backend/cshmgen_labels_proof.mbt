// Cshmgenproof.v, switch selection and labeled statements.
// See cshmgenproof.mbt for the license.

///|
fn prove_cshmgen_labels() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let prefix = "∀ ce : Ctypes_composite_env, ∀ ret : Ctypes_type, ∀ brk : Num, ∀ cnt : Num, "
  let args = "∀ sl : Clight_labeled_statements, ∀ tsl : Csharpminor_lbl_stmt, "
  let translation = (src : String, dst : String) => "cshmgen_transl_lbl_stmt(ce, ret, brk, cnt, \{src}) == OK(\{dst})"
  let tr = translation("sl", "tsl")
  let pieces = [thm("cshmgen_transl_lbl_stmt"), thm("cshmgen_transl_statement")]
  let inject = @ind_types.injectivity("res")
  let inversion = @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([inject])))
  let intro = seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac])
  let ind = @bool.specl(@list.List([
    tm("(s : Clight_statement) => T"), tm("(P : (Clight_labeled_statements) -> Bool)"),
  ]), thm("clight_statement_induct"))
  let ind = @simp.rewrite_rule(@list.List([]))(ind)
  let induct = seq([intro, @tactics.match_mp_tac(@bool.gen_all(ind)), @tactics.conj_tac])
  let prepare = seq([gens, rw(pieces + [inject]), @tactics.disch_tac])
  let invert_cons = seq([cshmgen_invert_bind("bind"), cshmgen_invert_bind("bind"), inversion, subst_vars()])
  let recurse = @tactics.first_assum(rule => @tactics.first_assum(h =>
    @tactics.assume_tac(@drule.match_mp(rule)(h)),
  ))
  let seq_src = "clight_seq_of_labeled_statement(sl)"
  let seq_tgt = "csharpminor_seq_of_lbl_stmt(tsl)"
  let seq_defs = [thm("clight_seq_of_labeled_statement"), thm("csharpminor_seq_of_lbl_stmt"), thm("bind")] + pieces
  lemma("cshmgen_transl_lbl_stmt_2", "\{prefix} \{args} \{tr} → cshmgen_transl_statement(ce, ret, brk, cnt, \{seq_src}) == OK(\{seq_tgt})",
    @tactics.thenl(induct, @list.List([
      seq([prepare, subst_vars(), rw(seq_defs)]),
      seq([strip, @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(pieces))), invert_cons,
        recurse, asm_rw(seq_defs)]),
    ])))
  let select_default = "cshmgen_transl_select_switch_default"
  let choice = (name : String) =>
    [thm("clight_select_switch_" + name), thm("csharpminor_select_switch_" + name)]
  let defaults = choice("default")
  let unroll_choice = [thm("bind")] + pieces
  let case_optional = (ty : String) => (goal : @tactics.Goal) => {
    let expected = @term_syntax.parse_type(ty)
    for v in @kernel.frees(goal.1) {
      if @kernel.type_of(v) == expected {
        return @tactics.struct_cases_tac(@bool.ispec(v, @ind_types.cases("option")))(goal)
      }
    }
    raise Failure("expected the optional switch value")
  }
  lemma(select_default,
    "\{prefix} \{args} \{tr} → \{translation("clight_select_switch_default(sl)", "csharpminor_select_switch_default(tsl)")}",
    @tactics.thenl(induct, @list.List([
      seq([prepare, subst_vars(), rw(defaults + pieces)]),
      seq([strip, @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(pieces))), invert_cons,
        recurse, rw(defaults), case_optional("Option[Int]"), cshmgen_match_conv(),
        asm_rw(unroll_choice)]),
    ])))
  let with_key = "∀ n : Int, "
  let select_case = "cshmgen_transl_select_switch_case"
  let src = "clight_select_switch_case(n, sl)"
  let dst = "csharpminor_select_switch_case(n, tsl)"
  let cases = choice("case")
  let cases_on_labels = @tactics.prove(tm(
    (
      #|  (∀ n : Int, ∀ s : Clight_statement, ∀ sl : Clight_labeled_statements,
      #|  clight_select_switch_case(n, Clight_LScons(NONE, s, sl)) == clight_select_switch_case(n, sl)) &&
      #|  (∀ n : Int, ∀ a : Int, ∀ s : Clight_statement, ∀ sl : Clight_labeled_statements,
      #|  clight_select_switch_case(n, Clight_LScons(SOME(a), s, sl)) ==
      #|    (if a == n { SOME(Clight_LScons(SOME(a), s, sl)) } else { clight_select_switch_case(n, sl) })) &&
      #|  (∀ n : Int, ∀ s : Csharpminor_stmt, ∀ sl : Csharpminor_lbl_stmt,
      #|  csharpminor_select_switch_case(n, Csharpminor_LScons(NONE, s, sl)) == csharpminor_select_switch_case(n, sl)) &&
      #|  (∀ n : Int, ∀ a : Int, ∀ s : Csharpminor_stmt, ∀ sl : Csharpminor_lbl_stmt,
      #|  csharpminor_select_switch_case(n, Csharpminor_LScons(SOME(a), s, sl)) ==
      #|    (if a == n { SOME(Csharpminor_LScons(SOME(a), s, sl)) } else { csharpminor_select_switch_case(n, sl) }))
    ),
  ), seq([rw(cases), cshmgen_match_conv(), rw([])]))
  let use_induction = @tactics.first_assum(h => @tactics.match_accept_tac(h))
  let choose_matching_label = seq([
    cshmgen_match_conv(), @tactics.exists_tac(tm("Csharpminor_LScons(SOME((a : Int)), (x : Csharpminor_stmt), (x' : Csharpminor_lbl_stmt))")),
    asm_rw(unroll_choice),
  ])
  let relation = "match \{src} { NONE => \{dst} == NONE; SOME(sl') => (∃ tsl' : Csharpminor_lbl_stmt, \{dst} == SOME(tsl') && \{translation("sl'", "tsl'")}) }"
  lemma(select_case,
    "\{prefix} \{args} \{with_key} \{tr} → (\{relation})",
    @tactics.thenl(induct, @list.List([
      seq([prepare, subst_vars(), rw(cases), cshmgen_match_conv(), rw([])]),
      seq([strip, @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(pieces))), invert_cons,
        recurse,
        @tactics.thenl(case_optional("Option[Int]"), @list.List([
          seq([rw([cases_on_labels]), use_induction]),
          seq([
            rw([cases_on_labels]),
            @tactics.thenl(@class.asm_cases_tac(tm("(a : Int) == (n : Int)")), @list.List([
              seq([asm_rw([]), choose_matching_label]),
              seq([asm_rw([]), use_induction]),
            ])),
          ]),
        ])),]),
    ])))
  let compute_case = @tactics.first_assum(h => {
    let (l, _) = @kernel.dest_eq(@kernel.concl(h))
    let (head, _) = @basics.strip_comb(l)
    guard head is Const("clight_select_switch_case", _) else { raise Failure("expected the source selection") }
    cshmgen_apply_facts(thm(select_case), 1, relation => {
      let exact = @bool.spec(tm("(n : Int)"), relation)
      let reduced = @simp.rewrite_rule(@list.List([h]))(exact)
      @tactics.strip_assume_tac(@equal.conv_rule(@equal.depth_conv(@ind_types.match_conv), reduced))
    })
  })
  lemma("cshmgen_transl_lbl_stmt_1",
    "\{prefix} \{args} \{with_key} \{tr} → \{translation("clight_select_switch(n, sl)", "csharpminor_select_switch(n, tsl)")}",
    seq([
      gens, @tactics.disch_tac,
      @tactics.disj_cases_then(h => @tactics.strip_assume_tac(h))(@bool.ispec(tm("clight_select_switch_case((n : Int), (sl : Clight_labeled_statements))"), @ind_types.cases("option"))),
      compute_case,
      asm_rw([thm("clight_select_switch"), thm("csharpminor_select_switch")]),
      cshmgen_match_conv(), asm_rw([]),
      cshmgen_apply_facts(thm(select_default), 1, h => @tactics.accept_tac(h)),
    ]))
}

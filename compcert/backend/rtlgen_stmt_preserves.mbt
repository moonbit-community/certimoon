// CompCert v3.18, backend/RTLgen.v and RTLgenspec.v. See rtlgen.mbt
// for the license. Successful computations preserve well-formedness
// and never change a previously populated instruction slot.

///|
/// A successful label translation must have updated the reserved
/// instruction. The fallback in handle_error only changes the diagnostic.
fn prove_rtlgen_label_operations() -> Unit raise {
  let ctx = "∀ ngoto : Ptree_tree[Positive], ∀ lbl : Positive, "
  let node = "∀ ns : Positive, "
  let result = "∀ s : Rtlgen_state, ∀ nd : Positive, ∀ t : Rtlgen_state, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let get = @common.tm("ptree_get((lbl : Positive), (ngoto : Ptree_tree[Positive]))")
  let split = @tactics.struct_cases_tac(@bool.ispec(get, @ind_types.cases("option")))
  let reduce = [thm("rtlgen_ret"), thm("rtlgen_error"), @ind_types.distinctness("res"),
    @ind_types.injectivity("res"), @pair.thm("PAIR_EQ"), @ind_types.injectivity("option")]
  let goto = thm("rtlgen_transl_goto")
  let label = thm("rtlgen_transl_label")
  lemma("rtlgen_transl_goto_inv", ctx + result + (
    #|rtlgen_transl_goto(ngoto, lbl, s) == OK((nd, t)) →
    #|  ptree_get(lbl, ngoto) == SOME(nd) && t == s
  ), seq([gens, rw([goto]), split, rw(reduce), op_meson([])]))
  lemma("rtlgen_transl_label_inv", ctx + node + result + (
    #|rtlgen_transl_label(ngoto, lbl, ns, s) == OK((nd, t)) →
    #|  (∃ n : Positive, ∃ u : Unit, ptree_get(lbl, ngoto) == SOME(n) &&
    #|    rtlgen_update_instr(n, Inop(ns), s) == OK((u, t)) && nd == ns)
  ), seq([
    gens, rw([label]), split, rw(reduce),
    @tactics.disch_then(h => rtlgen_runs(2, h, parts => {
      let simple = @simp.rewrite_rule(@list.List(reduce))
      let update = simple(cminorgen_apply("rtlgen_handle_error_inversion", [parts[0]]))
      @tactics.pop_assum_list(_ => op_meson([update, simple(parts[1])]))
    })),
  ]))
  let pass = thm("rtlgen_preserves")
  let solve = rtlgen_composition(["ret", "error", "update_instr"])
  lemma("rtlgen_transl_goto_preserves", ctx + "rtlgen_preserves(rtlgen_transl_goto(ngoto, lbl))",
    seq([gens, rw([pass, goto]), split, rw([]), solve]))
  lemma("rtlgen_transl_label_preserves", ctx + node + "rtlgen_preserves(rtlgen_transl_label(ngoto, lbl, ns))",
    seq([gens, rw([pass, label]), split, rw([]), solve]))
}

///|
fn prove_rtlgen_stmt_preserves() -> Unit raise {
  prove_rtlgen_label_operations()
  let pass = thm("rtlgen_preserves")
  let solve = rtlgen_composition([
    "ret", "error", "find_var", "alloc_regs", "alloc_reg", "alloc_optreg",
    "add_instr", "reserve_instr", "update_instr", "convert_builtin_res", "transl_expr",
    "transl_exprlist", "transl_condexpr", "transl_exit", "transl_exitexpr", "transl_label", "transl_goto",
  ])
  let step = (i : Int) => {
    let cases = match i {
      3 => cases_on("a2", "Sum[Cminorsel_expr, Positive]", "sum")
      4 => cases_on("a1", "Sum[Cminorsel_expr, Positive]", "sum")
      12 => seq([
        cases_on("a", "Option[Cminorsel_expr]", "option"),
        cases_on("rret", "Option[Positive]", "option"),
      ])
      _ => @tactics.all_tac
    }
    seq([
      @tactics.repeat_tac(@tactics.strip_tac), cases,
      @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([pass]))),
      rw([pass, thm("rtlgen_transl_stmt")]),
      if i == 7 {
        seq([
          @class.asm_cases_tac(@common.tm((
            $|(likely : \{rtlgen_likely})((a0 : Cminorsel_condexpr), (a1 : Cminorsel_stmt), (a2 : Cminorsel_stmt))
          ))),
          @tactics.pop_assum(h => rw([h])),
        ])
      } else { @tactics.all_tac },
      solve,
    ])
  }
  let steps = []
  for i in 0..<15 {
    steps.push(step(i))
  }
  lemma("rtlgen_transl_stmt_preserves", (
    $|∀ likely : \{rtlgen_likely}, ∀ m : Rtlgen_mapping, ∀ stmt : Cminorsel_stmt, ∀ nd : Positive,
    #|∀ nexits : List[Positive], ∀ ngoto : Ptree_tree[Positive], ∀ nret : Positive, ∀ rret : Option[Positive],
    #|rtlgen_preserves(rtlgen_transl_stmt(likely, m, stmt, nd, nexits, ngoto, nret, rret))
  ), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.match_mp_tac(thm("cminorsel_stmt_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(steps)),
  ]))
}

///|
fn prove_rtlgen_labels_preserves() -> Unit raise {
  let lm = "∀ lm : Ptree_tree[Positive], "
  let pass = thm("rtlgen_preserves")
  lemma("rtlgen_alloc_label_preserves", "∀ lbl : Positive, " + lm +
    "rtlgen_preserves(rtlgen_alloc_label(lbl, lm))", seq([
      @tactics.gen_tac, @tactics.gen_tac, rw([pass, thm("rtlgen_alloc_label")]),
      rtlgen_composition(["ret", "reserve_instr"]),
    ]))
  lemma("rtlgen_reserve_labels_preserves", "∀ stmt : Cminorsel_stmt, " + lm +
    "rtlgen_preserves(rtlgen_reserve_labels(stmt, lm))", seq([
      @tactics.match_mp_tac(thm("cminorsel_stmt_induct")),
      @tactics.repeat_tac(@tactics.conj_tac), @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([pass]))),
      rw([pass, thm("rtlgen_reserve_labels")]),
      rtlgen_composition(["ret", "alloc_label"]),
    ]))
}

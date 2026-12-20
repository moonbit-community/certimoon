// CompCert v3.18, Selection.v and Selectionproof.v. See selection.mbt
// for the license.

///|
test "Selection preserves argument order and propagates relocation and size through expressions" {
  @compcert_backend.load()
  let c = (n : Int) => "Cminor_Econst(Cminor_Ointconst(word(\{n})))"
  let cast = "Cminor_Eunop(Cminor_Ocast8unsigned, \{c(300)})"
  let div = "Cminor_Ebinop(Cminor_Odivu, \{cast}, \{c(4)})"
  let variable = "Cminor_Evar(XH)"
  let x = "CminorSel_Evar(XH)"
  let load = "Cminor_Eload(Mint32, Cminor_Econst(Cminor_Oaddrsymbol(XH, word(7))))"
  let args = "[\{variable}, \{load}, \{div}]"
  let cons = (a : String, b : String) => "CminorSel_Econs(\{a}, \{b})"
  let nil = "CminorSel_Enil"
  let symbol = "CminorSel_Eop(Oaddrsymbol(XH, word(7)), \{nil})"
  let defs = [
    "selection_sel_exprlist", "selection_sel_expr", "selection_sel_constant", "selection_sel_unop",
    "selection_sel_binop", "selectop_cast8unsigned", "selectop_andimm", "selectdiv_is_intconst",
    "selectdiv_divu", "integers_divu", "zdiv", "selection_load", "selectop_addrsymbol", "selectop_addressing",
  ]
  for relocate in ["F", "T"] {
    let reloc = "((id : Positive) => \{relocate})"
    let addr = if relocate == "F" { "Aglobal(XH, word(7)), \{nil}" } else {
      "Aindexed(integers_zero), \{cons(symbol, nil)}"
    }
    let read = "CminorSel_Eload(Mint32, \{addr})"
    let target = cons(x, cons(read, cons(selectop_literal("int", 11), nil)))
    selectop_check_integer("selection_sel_exprlist(\{reloc}, F, \{args}) == \{target}", defs)
    let rem = "Cminor_Ebinop(Cminor_Omod, \{variable}, \{c(3)})"
    for size in ["T", "F"] {
      selectop_check_integer(
        "selection_sel_expr(\{reloc}, \{size}, \{rem}) == selectdiv_modsimm(\{size}, \{x}, word(3))",
        defs + ["selectdiv_mods"],
      )
    }
  }
}

///|
/// Build a source evaluation, then specialize the simulation lemma.
/// The defined result fixes the witness uniquely.
test "Selection evaluates a translated Cminor subtraction to the source value" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let ge = "(genv_empty_genv(NIL) : Cminor_genv)"
  let tge = "(genv_empty_genv(NIL) : Cminorsel_genv)"
  let c = (n : Int) => "Cminor_Econst(Cminor_Ointconst(word(\{n})))"
  let expr = "Cminor_Ebinop(Cminor_Osub, \{c(29)}, \{c(11)})"
  let value = "Vint(word(18))"
  let eval = @bool.conjuncts_rule(th("cminor_eval_expr_rules")).to_array()
  let rw = (rules : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(rules))
  let source = @tactics.prove(tm(
    "cminor_eval_expr(\{ge}, Vundef, ptree_empty, mem_empty, \{expr}, \{value})"),
    @tactics.every(@list.List([
      @tactics.match_mp_tac(eval[3]),
      @tactics.exists_tac(tm("Vint(word(29))")), @tactics.exists_tac(tm("Vint(word(11))")),
      rw([th("cminor_eval_binop"), th("val_sub"), th("integers_sub_word")]),
      @tactics.conv_tac(@words.word_reduce_conv), rw([]),
      @tactics.conj_tac, @tactics.match_mp_tac(eval[1]), rw([th("cminor_eval_constant")]),
    ])))
  let reloc = "((id : Positive) => F)"
  let simulation = @drule.match_mp(th("selection_sel_expr_correct"))(source)
  let step = @bool.specl(@list.List([
    tge, reloc, "F", "(ptree_empty : Cminor_env)", "(NIL : Cminorsel_letenv)", "mem_empty",
  ].map(tm)), simulation)
  let target = "selection_sel_expr(\{reloc}, F, \{expr})"
  let proof = @tactics.prove(tm(
    "cminorsel_eval_expr(\{tge}, Vundef, ptree_empty, mem_empty, NIL, \{target}, \{value})"),
    @tactics.every(@list.List([
      @tactics.mp_tac(step),
      rw([th("genv_find_symbol"), th("genv_empty_genv_fields"), th("selection_env_lessdef"),
        th("ptree_gempty"), th("mem_extends_refl"), th("val_lessdef_iff"),
        @ind_types.distinctness("option"), @ind_types.distinctness("val")]),
      @meson.meson_tac(@list.List([])),
    ])))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

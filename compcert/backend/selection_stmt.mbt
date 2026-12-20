// CompCert v3.18, backend/Selection.v, sel_stmt. See selection.mbt
// for the license. Keep all target choices explicit. In particular the
// switch compiler may return any tree. A failed validation aborts the
// translation, with the same width-specific error as in CompCert.

///|
let selection_switch_compiler : String = "(Int, Num, Switch_table) -> Switch_comptree"

///|
let selection_options : String =
  selection_if_params + "∀ compile : \{selection_switch_compiler}, "

///|
let selection_stmt_params : String = selection_options +
  "∀ dm : \{selection_defmap}, ∀ ki : Ptree_tree[Unit], ∀ env : \{cmty_te}, "

///|
let selection_stmt_args : String = "reloc, size, heuristic, compile, dm, ki, env"

///|
fn define_selection_calls() -> Unit raise {
  let ctx = "∀ reloc : (Positive) -> Bool, ∀ size : Bool, ∀ dm : \{selection_defmap}, "
  let args = "∀ sg : Signature, ∀ fn1 : Cminor_expr, ∀ al : List[Cminor_expr], "
  let target = "INL(selection_sel_expr(reloc, size, fn1))"
  let values = "selection_sel_exprlist(reloc, size, al)"
  def("selection_sel_call", ctx + "∀ dst : Option[Positive], " + args + (
    #|selection_sel_call(reloc, size, dm, dst, sg, fn1, al) ==
    #|  (match selection_classify_call(dm, fn1) {
    $|    Selection_Call_default => CminorSel_Scall(dst, sg, \{target}, \{values});
    $|    Selection_Call_imm(id) => CminorSel_Scall(dst, sg, INR(id), \{values});
    #|    Selection_Call_builtin(ef) => selection_sel_builtin(reloc, size, dst, ef, al)
    #|  })
  ))
  // A tail call cannot be replaced by an assignment to a local.
  def("selection_sel_tailcall", ctx + args + (
    #|selection_sel_tailcall(reloc, size, dm, sg, fn1, al) ==
    #|  (match selection_classify_call(dm, fn1) {
    $|    Selection_Call_imm(id) => CminorSel_Stailcall(sg, INR(id), \{values});
    $|    other => CminorSel_Stailcall(sg, \{target}, \{values})
    #|  })
  ))
}

///|
fn define_selection_switch_stmt() -> Unit raise {
  let cases = (width : Int, name : String) => {
    let md = "two_power_nat(\{width})"
    let tree = "compile(\{md}, dfl, tbl)"
    let msg = @lib.coq_string("Selection: bad switch (\{name})")
    (
      $|(if switch_validate_switch(\{md}, dfl, tbl, \{tree}) {
      $|  OK(CminorSel_Sswitch(CminorSel_XElet(a, selection_sel_switch_\{name}(0, \{tree}))))
      $|} else { Error(msg(\{msg})) })
    )
  }
  def("selection_switch_stmt", (
    $|∀ compile : \{selection_switch_compiler}, ∀ long : Bool, ∀ a : Cminorsel_expr,
    #|∀ tbl : Switch_table, ∀ dfl : Num,
    #|selection_switch_stmt(compile, long, a, tbl, dfl) ==
    $|  (if long { \{cases(64, "long")} } else { \{cases(32, "int")} })
  ))
}

///|
/// The continuation is used only for the if-conversion heuristic. A
/// sequence translates its second statement first, so that translation
/// can serve as the continuation of the first. A loop resets it to skip.
fn define_selection_stmt() -> Unit raise {
  let args = selection_stmt_args
  let stmt = "selection_sel_stmt(" + args + ", "
  let expr = (a : String) => "selection_sel_expr(reloc, size, \{a})"
  rec_def("selection_sel_stmt", thm("cminor_stmt_recursion"), (
    $|(selection_sel_stmt : ((Positive) -> Bool, Bool, \{selection_if_heuristic}, \{selection_switch_compiler},
    $|  \{selection_defmap}, Ptree_tree[Unit], \{cmty_te}, Cminor_stmt, Cminorsel_stmt) -> Res[Cminorsel_stmt])
    $|  (\{args}, Cminor_Sskip, kont) == OK(CminorSel_Sskip) &&
    $|\{stmt}Cminor_Sassign(id, a), kont) == OK(CminorSel_Sassign(id, \{expr("a")})) &&
    $|\{stmt}Cminor_Sstore(chunk, a, b), kont) == OK(selection_store(reloc, chunk, \{expr("a")}, \{expr("b")})) &&
    $|\{stmt}Cminor_Scall(dst, sg, fn1, al), kont) == OK(selection_sel_call(reloc, size, dm, dst, sg, fn1, al)) &&
    $|\{stmt}Cminor_Stailcall(sg, fn1, al), kont) == OK(selection_sel_tailcall(reloc, size, dm, sg, fn1, al)) &&
    $|\{stmt}Cminor_Sbuiltin(dst, ef, al), kont) == OK(selection_sel_builtin(reloc, size, dst, ef, al)) &&
    $|\{stmt}Cminor_Sseq(s1, s2), kont) ==
    $|  bind(\{stmt}s2, kont), (t2 : Cminorsel_stmt) =>
    $|  bind(\{stmt}s1, t2), (t1 : Cminorsel_stmt) => OK(CminorSel_Sseq(t1, t2)))) &&
    $|\{stmt}Cminor_Sifthenelse(a, s1, s2), kont) ==
    #|  (match selection_if_conversion(reloc, size, heuristic, ki, env, a, s1, s2, kont) {
    #|    SOME(t) => OK(t);
    $|    NONE => bind(\{stmt}s1, kont), (t1 : Cminorsel_stmt) =>
    $|      bind(\{stmt}s2, kont), (t2 : Cminorsel_stmt) =>
    $|        OK(CminorSel_Sifthenelse(selection_condexpr_of_expr(\{expr("a")}), t1, t2))))
    #|  }) &&
    $|\{stmt}Cminor_Sloop(s), kont) ==
    $|  bind(\{stmt}s, CminorSel_Sskip), (t : Cminorsel_stmt) => OK(CminorSel_Sloop(t))) &&
    $|\{stmt}Cminor_Sblock(s), kont) ==
    $|  bind(\{stmt}s, kont), (t : Cminorsel_stmt) => OK(CminorSel_Sblock(t))) &&
    $|\{stmt}Cminor_Sexit(n), kont) == OK(CminorSel_Sexit(n)) &&
    $|\{stmt}Cminor_Sswitch(long, a, tbl, dfl), kont) ==
    $|  selection_switch_stmt(compile, long, \{expr("a")}, tbl, dfl) &&
    $|\{stmt}Cminor_Sreturn(oa), kont) == OK(CminorSel_Sreturn(option_map(selection_sel_expr(reloc, size), oa))) &&
    $|\{stmt}Cminor_Slabel(lbl, s), kont) ==
    $|  bind(\{stmt}s, kont), (t : Cminorsel_stmt) => OK(CminorSel_Slabel(lbl, t))) &&
    $|\{stmt}Cminor_Sgoto(lbl), kont) == OK(CminorSel_Sgoto(lbl))
  ))
}

///|
/// Connect the validator to the operational semantics. The source
/// switch argument fixes both the width and the unsigned key. Its
/// target value must be identical even under a memory extension.
fn prove_selection_switch_stmt() -> Unit raise {
  let step = @bool.conjuncts_rule(thm("cminorsel_step_rules")).to_array()[15]
  let run = (width : String) => seq([
    @tactics.repeat_tac(@tactics.gen_tac), rw([thm("selection_switch_stmt"),
      thm("val_lessdef_iff"), @ind_types.distinctness("val")]),
    @class.cond_cases_tac, rw([@ind_types.distinctness("res"), @ind_types.injectivity("res")]),
    @tactics.repeat_tac(@tactics.disch_tac), subst_vars(),
    @tactics.match_mp_tac(step), op_meson([thm("selection_sel_switch_" + width + "_correct")]),
  ])
  lemma("selection_switch_stmt_correct", (
    #|∀ long : Bool, ∀ v : Val, ∀ n : Int, switch_argument(long, v, n) →
    $|  (∀ compile : \{selection_switch_compiler}, ∀ a : Cminorsel_expr, ∀ tbl : Switch_table, ∀ dfl : Num,
    #|   ∀ ts : Cminorsel_stmt, ∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ k : Cminorsel_cont,
    #|   ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ tv : Val,
    #|   selection_switch_stmt(compile, long, a, tbl, dfl) == OK(ts) →
    #|   cminorsel_eval_expr(ge, sp, e, m, NIL, a, tv) → val_lessdef(v, tv) →
    #|   cminorsel_step(ge, CminorSel_State(f, ts, k, sp, e, m), NIL,
    #|     CminorSel_State(f, CminorSel_Sexit(switch_target(n, dfl, tbl)), k, sp, e, m)))
  ), seq([
    @tactics.match_mp_tac(thm("switch_argument_induct")),
    @tactics.thenl(@tactics.conj_tac, @list.List([run("int"), run("long")])),
  ]))
}

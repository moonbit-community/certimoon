// CompCert v3.18, backend/Selectionproof.v, eval_binop_lessdef.
// See selection.mbt for the license.

///|
fn prove_selection_binary_lessdef() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let none = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  let less = thm("val_lessdef_iff")
  let rules = thm("val_lessdef_rules")
  let args = "∀ v1 : Val, ∀ v1' : Val, ∀ v2 : Val, ∀ v2' : Val, ∀ v : Val, ∀ m : Mem, ∀ m' : Mem, "
  let ext = "val_lessdef(v1, v1') → val_lessdef(v2, v2') → mem_extends(m, m') → "
  let statement = (a : String, b : String) =>
    args + "\{a} == SOME(v) → " + ext + "(∃ v' : Val, \{b} == SOME(v') && val_lessdef(v, v'))"

  // Unsigned comparisons can consult memory. A successful long comparison
  // must return the same boolean, while the int result may refine Vundef.
  let vp = thm("mem_valid_pointer_extends")
  let cmpu = @tactics.prove(@common.tm("∀ c : Comparison, " + statement(
    "SOME(val_cmpu(mem_valid_pointer(m), c, v1, v2))",
    "SOME(val_cmpu(mem_valid_pointer(m'), c, v1', v2'))",
  )), seq([
    gens, rw([thm("val_cmpu"), some]), @tactics.disch_tac, subst_vars(),
    @tactics.repeat_tac(@tactics.disch_tac),
    @tactics.exists_tac(@common.tm("val_of_optbool(val_cmpu_bool(mem_valid_pointer(m'), c, v1', v2'))")),
    rw([]), @tactics.match_mp_tac(thm("of_optbool_lessdef")),
    op_meson([thm("cmpu_bool_lessdef"), vp]),
  ]))
  let mapped = @tactics.prove(@common.tm((
    #|∀ p : Option[Bool], ∀ q : Option[Bool], ∀ v : Val,
    #|option_map(val_of_bool, p) == SOME(v) →
    #|(∀ b : Bool, p == SOME(b) → q == SOME(b)) → option_map(val_of_bool, q) == SOME(v)
  )), seq([
    gens, cases_on("p", "Option[Bool]", "option"), cases_on("q", "Option[Bool]", "option"),
    rw([thm("option_map"), some, none]), op_meson([]),
  ]))
  let cmplu = @tactics.prove(@common.tm("∀ c : Comparison, " + statement(
    "val_cmplu(mem_valid_pointer(m), c, v1, v2)",
    "val_cmplu(mem_valid_pointer(m'), c, v1', v2')",
  )), seq([
    gens, rw([thm("val_cmplu")]), @tactics.disch_then(h => seq([
      @tactics.repeat_tac(@tactics.disch_tac),
      @tactics.exists_tac(@common.tm("(v : Val)")), rw([rules]),
      @tactics.match_mp_tac(@drule.match_mp(mapped)(h)), op_meson([thm("cmplu_bool_lessdef"), vp]),
    ])),
  ]))

  // Other operators are independent of memory. When either operand is
  // Vundef a total operator returns Vundef and a partial one fails.
  let undef : @tactics.ThmTactic = ev => {
    let red = op_scalar_rules(@kernel.concl(ev)) + [
      some, none, thm("val_cmp_bool"), thm("val_cmpf_bool"), thm("val_cmpfs_bool"),
      thm("val_cmpl_bool"), thm("val_of_optbool"), thm("option_map"),
    ]
    seq([
      @tactics.mp_tac(@simp.rewrite_rule(@list.List(red))(ev)),
      rw([some]), @tactics.disch_tac, subst_vars(), op_meson([]),
    ])
  }
  let unchanged = seq([
    @tactics.exists_tac(@common.tm("(v : Val)")),
    @simp.asm_rewrite_tac(@list.List([])), @tactics.no_tac,
  ])
  let ordinary = seq([
    @tactics.disch_tac, rw([less]), @tactics.strip_tac, @tactics.strip_tac, subst_vars(),
    @tactics.disch_then(_ => @tactics.orelse_tac(unchanged, @tactics.pop_assum(undef))),
  ])
  lemma("selection_eval_binop_lessdef", "∀ op : Cminor_binary_operation, " + statement(
    "cminor_eval_binop(op, v1, v2, m)", "cminor_eval_binop(op, v1', v2', m')",
  ), seq([
    gens, cases_on("op", "Cminor_binary_operation", "cminor_binary_operation"),
    rw([thm("cminor_eval_binop")]),
    @tactics.first(@list.List([
      @tactics.match_accept_tac(cmpu), @tactics.match_accept_tac(cmplu), ordinary,
    ])),
  ]))
}

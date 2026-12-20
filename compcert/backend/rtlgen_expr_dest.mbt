// CompCert v3.18, backend/RTLgenspec.v. See rtlgen.mbt for the license.
// A variable can be read directly from its own register. Other
// destinations have to allow a write without disturbing protected values.

///|
fn define_rtlgen_dest() -> Unit raise {
  def("rtlgen_dest_ok", (
    #|∀ m : Rtlgen_mapping, ∀ pr : List[Positive], ∀ a : Cminorsel_expr,
    #|∀ rd : Positive, ∀ dst : Option[Positive],
    #|rtlgen_dest_ok(m, pr, a, rd, dst) ==
    #|  (((match a {
    #|     CminorSel_Evar(id) => ptree_get(id, rtlgen_map_vars(m)) == SOME(rd);
    #|     CminorSel_Eletvar(n) => list_nth_z(rtlgen_map_letvars(m), int_of_num(n)) == SOME(rd);
    #|     other => F
    #|   }) && dst == NONE) || (rtlgen_reg_map_ok(m, rd, dst) && !MEM(rd, pr)))
  ))
}

///|
fn prove_rtlgen_dest() -> Unit raise {
  let ctx = "∀ m : Rtlgen_mapping, ∀ pr : List[Positive], "
  let regs = "∀ rd : Positive, ∀ dst : Option[Positive], "
  let write = "rtlgen_reg_map_ok(m, rd, dst) && !MEM(rd, pr)"
  let dest = thm("rtlgen_dest_ok")
  let cases = thm("rtlgen_reg_map_ok_cases")
  let some = @ind_types.injectivity("option")
  let none = @ind_types.distinctness("option")
  let mem_cons = @lists.thm("MEM")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  lemma("rtlgen_target_dest", ctx + (
    #|∀ a : Cminorsel_expr, ∀ rd : Positive,
    #|rtlgen_target_reg_ok(m, pr, a, rd) → rtlgen_dest_ok(m, pr, a, rd, NONE)
  ), seq([
    @tactics.match_mp_tac(thm("rtlgen_target_reg_ok_induct")),
    @tactics.repeat_tac(@tactics.conj_tac), rw([dest]), strip,
    op_meson([@bool.conjunct1(thm("rtlgen_reg_map_ok_rules"))]),
  ]))
  lemma("rtlgen_write_dest", ctx + regs + "\{write} → " + (
    #|(∀ a : Cminorsel_expr, rtlgen_dest_ok(m, pr, a, rd, dst))
  ), seq([gens, @tactics.disch_then(ok => seq([
    gens, rw([dest]), @tactics.disj2_tac, @tactics.accept_tac(ok),
  ]))]))
  lemma("rtlgen_write_let", ctx + regs + "∀ r : Positive, \{write} → !(rd == r) → " + (
    #|(∀ a : Cminorsel_expr, rtlgen_dest_ok(rtlgen_add_letvar(m, r), pr, a, rd, dst))
  ), seq([
    gens, @tactics.disch_tac, @tactics.disch_tac, gens, rw([dest]), @tactics.disj2_tac,
    @tactics.pop_assum_list(hs => seq([
      @tactics.mp_tac(cminorgen_join(hs.to_array())),
      rw([cases, thm("rtlgen_reg_in_map"), thm("rtlgen_add_letvar"),
        thm("rtlgen_map_vars"), thm("rtlgen_map_letvars"), mem_cons]),
      op_meson([]),
    ])),
  ]))
  for item in [
    ("var", "∀ id : Positive, ", "CminorSel_Evar(id)", "ptree_get(id, rtlgen_map_vars(m))"),
    ("letvar", "∀ n : Num, ", "CminorSel_Eletvar(n)", "list_nth_z(rtlgen_map_letvars(m), int_of_num(n))"),
  ] {
    let (name, binder, expr, lookup) = item
    lemma("rtlgen_dest_" + name, ctx + binder + regs + "∀ r : Positive, " + (
      $|rtlgen_dest_ok(m, pr, \{expr}, rd, dst) → \{lookup} == SOME(r) →
      $|  ((rd == r && dst == NONE) || (\{write}))
    ), seq([rw([dest]), op_meson([some])]))
  }
  lemma("rtlgen_assign_dest", (
    #|∀ m : Rtlgen_mapping, ∀ s : Rtlgen_state, ∀ rd : Positive, ∀ id : Positive,
    #|rtlgen_map_valid(m, s) → rtlgen_reg_map_ok(m, rd, SOME(id)) →
    #|  (∀ a : Cminorsel_expr, rtlgen_dest_ok(m, NIL, a, rd, SOME(id)) && rtlgen_reg_valid(rd, s))
  ), seq([
    rw([dest, none, mem_cons, cases, some, thm("rtlgen_map_valid"), thm("rtlgen_reg_in_map")]),
    op_meson([]),
  ]))
}

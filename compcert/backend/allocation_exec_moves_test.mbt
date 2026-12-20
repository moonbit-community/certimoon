// Apply Allocproof.v's execution lemma to a copy, spill and reload.
// See allocation.mbt for the license.

///|
test "Allocation executes a spill and reload and delivers 42 to R10" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let slot = "Local, int_of_num(0), Tint"
  let moves = "[Alloc_MV(R(R5), R(R6)), Alloc_MV(R(R6), S(\{slot})), Alloc_MV(S(\{slot}), R(R10))]"
  let code = "[Lop(Omove, [R5], R6), Lsetstack(R6, \{slot}), Lgetstack(\{slot}, R10), Lreturn]"
  let f = "Ltl_Mkfunction(signature_main, int_of_num(0), Nodes(Node010(\{code})), XH)"
  let ge = "(genv_empty_genv(NIL) : Ltl_genv)"
  let value = "Vint(word(42))"
  let ls = "locmap_set(R(R5), \{value}, locmap_init(Vundef))"
  let src = "[Alloc_Eq(Alloc_Full, XH, R(R5))]"
  let dst = "[Alloc_Eq(Alloc_Full, XH, R(R10))]"
  let apply = @bool.ispecl(@list.List([
    ge, moves, "(r : Positive) => Tint", "pmap_init(\{value})", "(NIL : List[Ltl_stackframe])",
    f, "Vundef", "[Lreturn]", "mem_empty", dst, src, ls,
  ].map(tm)), th("allocation_exec_moves"))
  let rules = allocation_transfer_rules([
    "allocation_can_undef_except", "allocation_destroyed_by_move", "destroyed_by_op", "destroyed_by_setstack",
    "ltl_destroyed_by_getstack", "allocation_well_typed_move", "allocation_loc_type_compat",
    "allocation_sel_type", "loc_type", "subtype", "allocation_subst_loc", "allocation_subst_loc_map",
    "loc_diff", "locations_typesize", "orderedslot_lt", "indexedslot_index", "orderedtyp_lt", "indexedtyp_index",
  ])
  let eval = @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(rules))),
    @int.int_red_conv, @calc_num.num_red_conv,
  ])))
  let track = @tactics.prove(@basics.dest_imp(@kernel.concl(apply)).0, @tactics.conv_tac(eval))
  let proof = @simp.rewrite_rule(@list.List([
    "allocation_wf_moves", "allocation_wf_move", "allocation_expand_moves", "allocation_expand_move",
    "allocation_satisf", "allocation_sel_val", "allocation_ereg", "allocation_ekind", "allocation_eloc",
    "rtltyping_wt_regset", "pmap_gi", "locmap_gss_reg", "val_has_type", "val_lessdef_cases",
  ].map(th) + [
    @lists.thm("ALL"), @lists.thm("MEM"), @lists.thm("APPEND"), @lists.thm("MAP"),
    @theorems.thm("FORALL_UNWIND_THM2"), @ind_types.distinctness("val"),
  ]))(@bool.mp(apply, track))
  let expected = tm((
    $|∃ last : Ltl_locset, smallstep_star(ltl_step, \{ge},
    $|  Ltl_Block(NIL, \{f}, Vundef, \{code}, \{ls}, mem_empty), NIL,
    $|  Ltl_Block(NIL, \{f}, Vundef, [Lreturn], last, mem_empty)) && last(R(R10)) == \{value}
  ))
  assert_true(@basics.aconv(@kernel.concl(proof), expected))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

// Inversions for the parsers and the PTree.combine specialization.
// CompCert v3.18, backend/Allocation.v. See allocation_pair.mbt for license.
// pair_extract_sound and pair_exit_sound replace repeated MonadInv steps.
// pair_at_some and pair_step_some characterize successful insertion.
// pair_fold_sound and pair_fold_complete lift them to the RTL bindings.
// For completeness the fold requires consistent values at the queried key.
// ptree_elements_complete supplies this fact for elements of an RTL map.

///|
fn prove_allocation_pair() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let opt = [@ind_types.distinctness("option"), @ind_types.injectivity("option")]
  let parsed = @common.tm("allocation_extract_moves_rec((ext : Bool), NIL, (b : Ltl_bblock))")
  lemma("allocation_pair_extract_sound", (
    #|∀ ext : Bool, ∀ b : Ltl_bblock, ∀ cont : (Allocation_moves, Ltl_bblock) -> Option[Allocation_block_shape],
    #|∀ sh : Allocation_block_shape, allocation_pair_extract(ext, b, cont) == SOME(sh) →
    #|  (∃ mv : Allocation_moves, ∃ tail : Ltl_bblock,
    #|    allocation_wf_moves(mv) && b == allocation_expand_moves(mv, tail) && cont(mv, tail) == SOME(sh))
  ), seq([
    gens, @tactics.struct_cases_then(h => seq([
      @tactics.mp_tac(@drule.match_mp(thm("allocation_extract_moves_rec_sound"))(h)),
      rw([thm("allocation_pair_extract"), h, thm("allocation_wf_moves"), thm("allocation_expand_moves"),
        @lists.thm("ALL"), @lists.thm("REVERSE"), @lists.thm("MAP"), @lists.thm("APPEND")]),
      op_meson([]),
    ]))(@bool.ispec(parsed, @pair.thm("PAIR_SURJECTIVE"))),
  ]))
  let guarded = @tactics.prove(@common.tm((
    #|∀ p : Bool, ∀ x : A, ∀ y : A, ((if p { SOME(x) } else { NONE }) == SOME(y)) == (p && y == x)
  )), seq([gens, @class.cond_cases_tac, kildall_asm_rw(opt), op_meson([])]))
  lemma("allocation_pair_exit_sound", (
    #|∀ ext : Bool, ∀ s : Positive, ∀ b : Ltl_bblock, ∀ build : (Allocation_moves) -> Allocation_block_shape,
    #|∀ sh : Allocation_block_shape, allocation_pair_exit(ext, s, b, build) == SOME(sh) →
    #|  (∃ mv : Allocation_moves, ∃ k : Ltl_bblock,
    #|    allocation_wf_moves(mv) && b == allocation_expand_moves(mv, CONS(Lbranch(s), k)) && sh == build(mv))
  ), seq([
    gens, rw([thm("allocation_pair_exit")]),
    @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(thm("allocation_pair_extract_sound"))(h))),
    rw([guarded]), op_meson([thm("allocation_check_succ_sound")]),
  ]))
}

///|
fn prove_allocation_pair_codes() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let opt = [@ind_types.distinctness("option"), @ind_types.injectivity("option")]
  let at = thm("allocation_pair_at")
  lemma("allocation_pair_at_some", (
    #|∀ f2 : Ltl_function, ∀ pc : Positive, ∀ i : Rtl_instruction, ∀ sh : Allocation_block_shape,
    #| (allocation_pair_at(f2, pc, i) == SOME(sh)) ==
    #| (∃ b : Ltl_bblock, ptree_get(pc, ltl_fn_code(f2)) == SOME(b) && allocation_pair_instr_block(i, b) == SOME(sh))
  ), seq([gens, kildall_split("ptree_get((pc : Positive), ltl_fn_code((f2 : Ltl_function)))", "option"),
    kildall_asm_rw([at] + opt), op_meson([])]))
  lemma("allocation_pair_step_some", (
    #|∀ f2 : Ltl_function, ∀ shapes : Ptree_tree[Allocation_block_shape], ∀ p : Positive,
    #|∀ i : Rtl_instruction, ∀ pc : Positive, ∀ sh : Allocation_block_shape,
    #| (ptree_get(pc, allocation_pair_step(f2, shapes, p, i)) == SOME(sh)) ==
    #| ((pc == p && allocation_pair_at(f2, p, i) == SOME(sh)) ||
    #|  ((!(pc == p) || allocation_pair_at(f2, p, i) == NONE) && ptree_get(pc, shapes) == SOME(sh)))
  ), seq([gens, kildall_split("allocation_pair_at((f2 : Ltl_function), (p : Positive), (i : Rtl_instruction))", "option"),
    kildall_asm_rw([thm("allocation_pair_step"), thm("ptree_gsspec")] + opt),
    @class.cond_cases_tac, kildall_asm_rw(opt)]))
  let args = (
    #|∀ f2 : Ltl_function, ∀ l : List[(Positive, Rtl_instruction)], ∀ shapes : Ptree_tree[Allocation_block_shape],
    #|∀ pc : Positive, ∀ sh : Allocation_block_shape,
  )
  let result = (
    #|ptree_get(pc, fold_left((m : Ptree_tree[Allocation_block_shape]) => (kv : (Positive, Rtl_instruction)) =>
    #|  allocation_pair_step(f2, m, FST(kv), SND(kv)), l, shapes)) == SOME(sh)
  )
  let equations = [thm("fold_left"), @lists.thm("MEM"), @pair.thm("PAIR_EQ"), @pair.thm("FST"), @pair.thm("SND")]
  let cons = seq([
    @tactics.struct_cases_tac(@bool.ispec(@common.tm("(h : (Positive, Rtl_instruction))"), @pair.thm("PAIR_SURJECTIVE"))),
    gens, rw(equations),
  ])
  let step = thm("allocation_pair_step_some")
  lemma("allocation_pair_fold_sound", (
    $|\{args} \{result} → (ptree_get(pc, shapes) == SOME(sh) ||
    #|  (∃ i : Rtl_instruction, MEM((pc, i), l) && allocation_pair_at(f2, pc, i) == SOME(sh)))
  ), seq([@tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
    rw(equations),
    seq([cons, @tactics.disch_then(h => @tactics.first_x_assum(ih => @tactics.mp_tac(@drule.match_mp(ih)(h)))),
      rw([step]), op_meson([])]),
  ]))]))
  lemma("allocation_pair_fold_complete", (
    $|\{args} ∀ i : Rtl_instruction,
    #| (∀ i' : Rtl_instruction, MEM((pc, i'), l) → i' == i) && allocation_pair_at(f2, pc, i) == SOME(sh) &&
    $| (ptree_get(pc, shapes) == SOME(sh) || MEM((pc, i), l)) → \{result}
  ), seq([@tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
    seq([rw(equations), op_meson([])]),
    seq([cons, @tactics.disch_tac, @tactics.first_x_assum(ih => @tactics.match_mp_tac(ih)),
      @tactics.exists_tac(@common.tm("(i : Rtl_instruction)")), rw([step]), op_meson([])]),
  ]))]))
  let inputs = [
    "(f2 : Ltl_function)", "ptree_elements(rtl_fn_code((f1 : Rtl_function)))",
    "(ptree_empty : Ptree_tree[Allocation_block_shape])", "(pc : Positive)", "(sh : Allocation_block_shape)",
  ]
  let found = thm("allocation_pair_at_some")
  let unique = thm("ptree_elements_complete")
  lemma("allocation_pair_codes_some", (
    #|∀ f1 : Rtl_function, ∀ f2 : Ltl_function, ∀ pc : Positive, ∀ sh : Allocation_block_shape,
    #| (ptree_get(pc, allocation_pair_codes(f1, f2)) == SOME(sh)) ==
    #| (∃ i : Rtl_instruction, ∃ b : Ltl_bblock,
    #|    ptree_get(pc, rtl_fn_code(f1)) == SOME(i) && ptree_get(pc, ltl_fn_code(f2)) == SOME(b) &&
    #|    allocation_pair_instr_block(i, b) == SOME(sh))
  ), seq([
    gens, rw([thm("allocation_pair_codes"), thm("ptree_fold_spec")]),
    @tactics.thenl(@tactics.eq_tac, @list.List([
      seq([@tactics.mp_tac(kildall_spec_at(thm("allocation_pair_fold_sound"), inputs)),
        rw([thm("ptree_gempty"), found] + opt), op_meson([unique])]),
      seq([@tactics.strip_tac, @tactics.match_mp_tac(kildall_spec_at(thm("allocation_pair_fold_complete"), inputs)),
        @tactics.exists_tac(@common.tm("(i : Rtl_instruction)")),
        rw([found, thm("ptree_gempty")] + opt),
        op_meson([unique, thm("ptree_elements_correct"), @ind_types.injectivity("option")])]),
    ])),
  ]))
}

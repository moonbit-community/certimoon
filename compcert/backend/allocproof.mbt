// CompCert v3.18, backend/Allocproof.v through matching_instr_block.
// See allocation.mbt for the license. Program matching depends
// on the complete validator and follows in the whole-program proof.

///|
// After parsing an initial sequence of moves, split the residual block
// into its first instruction and tail. Only the expected head and, for
// a dead operation or load, a direct branch can be accepted.
fn allocation_parse_prefix(h : @kernel.Thm) -> @tactics.Tactic raise {
  let parsed = @drule.match_mp(thm("allocation_pair_extract_sound"))(h)
  @tactics.choose_then(moves => @tactics.choose_then(body => {
    let facts = @bool.conjuncts_rule(body).to_array()
    let tail = @kernel.rand(@equal.rhs(@kernel.concl(facts[1])))
    seq([
      @tactics.assume_tac(facts[0]), @tactics.subst1_tac(facts[1]),
      @tactics.mp_tac(facts[2]),
      @tactics.struct_cases_then(eq => {
        let block = @equal.rhs(@kernel.concl(eq))
        if @kernel.is_comb(block) {
          let head = @kernel.rand(@kernel.rator(block))
          seq([
            @tactics.subst1_tac(eq),
            @tactics.struct_cases_tac(@bool.ispec(head, @ind_types.cases("ltl_instruction"))),
          ])
        } else {
          @tactics.subst1_tac(eq)
        }
      })(@bool.ispec(tail, @ind_types.cases("list"))),
    ])
  })(moves))(parsed)
}

///|
fn prove_allocation_blocks() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let rules = @bool.conjuncts_rule(thm("allocation_expand_block_shape_rules")).to_array()
  let guarded = @tactics.prove(@common.tm((
    #|∀ p : Bool, ∀ r : Option[A], ∀ x : A,
    #|  ((if p { r } else { NONE }) == SOME(x)) == (p && r == SOME(x))
  )), seq([gens, @class.cond_cases_tac, rw([@ind_types.distinctness("option")])]))
  let opt = [guarded, @ind_types.distinctness("option"), @ind_types.injectivity("option")]
  let invert = (name : String) => @tactics.first_x_assum(h =>
    @tactics.strip_assume_tac(@drule.match_mp(thm(name))(h)))
  let finish = (indices : Array[Int]) => seq([
    subst_vars(), rw([]),
    @tactics.first(@list.List(indices.map(i => @tactics.match_mp_tac(rules[i])))),
    @simp.asm_rewrite_tac(@list.List([])),
  ])
  let exit_block = (index : Int) => seq([
    @tactics.disch_then(h => @tactics.strip_assume_tac(@drule.match_mp(thm("allocation_pair_exit_sound"))(h))),
    finish([index]),
  ])
  let parse = (indices : Array[Int]) => seq([
    @tactics.disch_then(allocation_parse_prefix),
    rw(opt + [thm("allocation_check_succ")]),
    @tactics.disch_then(@tactics.strip_assume_tac),
    @tactics.try_tac(invert("allocation_pair_exit_sound")),
    finish(indices),
  ])
  let ctx = "∀ b : Ltl_bblock, ∀ sh : Allocation_block_shape, "
  lemma("allocation_pair_iop_block_sound", (
    #|∀ op : Operation, ∀ args : List[Positive], ∀ res : Positive, ∀ s : Positive,
    $|\{ctx} allocation_pair_iop_block(op, args, res, s, b) == SOME(sh) →
    #|  allocation_expand_block_shape(sh, Iop(op, args, res, s), b)
  ), seq([gens, rw([thm("allocation_pair_iop_block")]), parse([5, 6])]))
  let op = @tactics.struct_cases_then(eq => seq([
    rw([eq]),
    @tactics.first(@list.List([
      @tactics.match_accept_tac(thm("allocation_pair_iop_block_sound")),
      seq([
        @tactics.mp_tac(@drule.match_mp(thm("allocation_classify_operation_correct"))(eq)),
        rw([]), @tactics.disch_then(@tactics.strip_assume_tac), subst_vars(), exit_block(1),
      ]),
    ])),
  ]))(@bool.ispec(@common.tm("allocation_classify_operation((a0 : Operation), (a1 : List[Positive]))"),
    @ind_types.cases("allocation_operation_kind")))
  let store = seq([
    @tactics.disch_then(allocation_parse_prefix), rw(opt),
    @tactics.disch_then(@tactics.strip_assume_tac), invert("allocation_check_succ_sound"), finish([12]),
  ])
  let cases = [exit_block(0), op, parse([7, 11]), store, parse([14]), parse([15]),
    parse([16]), parse([17]), parse([18]), parse([19])]
  let checked : Array[@tactics.Tactic] = []
  for i, tac in cases {
    checked.push(stage("allocation instruction \{i}", seq([rw([thm("allocation_pair_instr_block")]), tac])))
  }
  lemma("allocation_pair_instr_block_sound", "∀ i : Rtl_instruction, " + ctx + (
    #|allocation_pair_instr_block(i, b) == SOME(sh) → allocation_expand_block_shape(sh, i, b)
  ), seq([gens, @tactics.thenl(cases_on("i", "Rtl_instruction", "rtl_instruction"), @list.List(checked))]))
  lemma("allocation_matching_instr_block", (
    #|∀ f1 : Rtl_function, ∀ f2 : Ltl_function, ∀ pc : Positive,
    #|∀ sh : Allocation_block_shape, ∀ i : Rtl_instruction,
    #|ptree_get(pc, allocation_pair_codes(f1, f2)) == SOME(sh) → ptree_get(pc, rtl_fn_code(f1)) == SOME(i) →
    #|  (∃ b : Ltl_bblock, ptree_get(pc, ltl_fn_code(f2)) == SOME(b) && allocation_expand_block_shape(sh, i, b))
  ), seq([rw([thm("allocation_pair_codes_some")]), op_meson([
    @ind_types.injectivity("option"), thm("allocation_pair_instr_block_sound"),
  ])]))
  // The LTL entry block may be separate from every paired instruction.
  // It must be a well-formed extended move prefix and a branch to RTL.
  let entry = @common.tm("ptree_get(ltl_fn_entrypoint((f2 : Ltl_function)), ltl_fn_code(f2))")
  lemma("allocation_pair_entrypoints_sound", (
    #|∀ f1 : Rtl_function, ∀ f2 : Ltl_function, ∀ mv : Allocation_moves,
    #|allocation_pair_entrypoints(f1, f2) == SOME(mv) →
    #|  allocation_wf_moves(mv) && (∃ k : Ltl_bblock,
    #|    ptree_get(ltl_fn_entrypoint(f2), ltl_fn_code(f2)) ==
    #|      SOME(allocation_expand_moves(mv, CONS(Lbranch(rtl_fn_entrypoint(f1)), k))))
  ), seq([
    gens, rw([thm("allocation_pair_entrypoints")]),
    @tactics.struct_cases_then(at => {
      let block = @equal.rhs(@kernel.concl(at))
      if @kernel.is_comb(block) {
        let parse = @kernel.mk_comb(@common.tm("allocation_extract_moves_ext(NIL)"), @kernel.rand(block))
        let pair = @bool.ispec(parse, @pair.thm("PAIR_SURJECTIVE"))
        @tactics.struct_cases_then(parts => seq([
          @tactics.mp_tac(@drule.match_mp(thm("allocation_extract_moves_ext_sound"))(parts)),
          rw([at, parts] + opt), op_meson([thm("allocation_check_succ_sound")]),
        ]))(pair)
      } else {
        rw([at] + opt)
      }
    })(@bool.ispec(entry, @ind_types.cases("option"))),
  ]))
}

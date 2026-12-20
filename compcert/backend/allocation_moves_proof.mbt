// CompCert v3.18, backend/Allocproof.v. See allocation.mbt for
// the license. One induction proves both versions of extract_moves.

///|
fn prove_allocation_moves() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let classify = thm("allocation_classify_operation")
  let arity = seq([
    rw([classify]), @tactics.repeat_tac(@class.cond_cases_tac),
    @tactics.disch_tac, subst_vars(), rw([]),
  ])
  lemma("allocation_classify_operation_correct", (
    #|∀ op : Operation, ∀ args : List[A], ∀ k : Allocation_operation_kind[A],
    #|allocation_classify_operation(op, args) == k →
    #|  (match k {
    #|    Alloc_Omove(a) => op == Omove && args == CONS(a, NIL);
    #|    Alloc_Omakelong(a, b) => op == Omakelong && args == CONS(a, CONS(b, NIL));
    #|    Alloc_Olowlong(a) => op == Olowlong && args == CONS(a, NIL);
    #|    Alloc_Ohighlong(a) => op == Ohighlong && args == CONS(a, NIL);
    #|    Alloc_other(op', args') => op == op' && args == args'
    #|  })
  ), seq([
    gens,
    @tactics.thenl(cases_on("args", "List[A]", "list"), @list.List([
      arity, @tactics.thenl(cases_on("a1", "List[A]", "list"), @list.List([
        arity, seq([cases_on("a1'", "List[A]", "list"), arity]),
      ])),
    ])),
  ]))
  let decode = thm("allocation_decode_move")
  let single = [thm("allocation_wf_move"), thm("allocation_expand_move")]
  let opt = [@ind_types.distinctness("option"), @ind_types.injectivity("option")]
  let args = "(op : Operation), (args : List[Mreg])"
  let invert = (name : String, ty : String) => seq([
    kildall_split("\{name}(\{args})", ty), @simp.asm_rewrite_tac(@list.List(opt)),
    @tactics.first_assum(h => @tactics.mp_tac(@drule.match_mp(thm(name + "_correct"))(h))),
    rw([]), strip, subst_vars(), rw(single),
  ])
  let op = @tactics.prove(@common.tm((
    #|∀ ext : Bool, ∀ op : Operation, ∀ args : List[Mreg], ∀ res : Mreg, ∀ m : Allocation_move,
    #|allocation_decode_move(ext, Lop(op, args, res)) == SOME(m) →
    #|  allocation_wf_move(m) && Lop(op, args, res) == allocation_expand_move(m)
  )), seq([
    gens, rw([decode]), @tactics.thenl(@class.cond_cases_tac, @list.List([
      invert("allocation_classify_operation", "allocation_operation_kind"),
      invert("is_move_operation", "option"),
    ])),
  ]))
  lemma("allocation_decode_move_sound", (
    #|∀ ext : Bool, ∀ i : Ltl_instruction, ∀ m : Allocation_move,
    #|allocation_decode_move(ext, i) == SOME(m) →
    #|  allocation_wf_move(m) && i == allocation_expand_move(m)
  ), seq([
    gens, cases_on("i", "Ltl_instruction", "ltl_instruction"),
    @tactics.try_tac(@tactics.match_accept_tac(op)), rw([decode] + opt),
    @tactics.disch_tac, subst_vars(), rw(single),
  ]))
  let rev = @lists.thm("REVERSE")
  let map = @lists.thm("MAP")
  let append = @lists.thm("APPEND")
  let expand = thm("allocation_expand_moves")
  lemma("allocation_expand_moves_cons", (
    #|∀ m : Allocation_move, ∀ accu : Allocation_moves, ∀ b : Ltl_bblock,
    #|allocation_expand_moves(REVERSE(CONS(m, accu)), b) ==
    #|  allocation_expand_moves(REVERSE(accu), CONS(allocation_expand_move(m), b))
  ), rw([expand, rev, @lists.thm("MAP_APPEND"), map, @equal.gsym(@lists.thm("APPEND_ASSOC")), append]))
  let wf = thm("allocation_wf_moves")
  let all = @lists.thm("ALL")
  let reversed = @tactics.prove(@common.tm((
    #|∀ accu : Allocation_moves, allocation_wf_moves(REVERSE(accu)) == allocation_wf_moves(accu)
  )), seq([
    rw([wf]), @lists.list_induct_tac, rw([rev, @lists.thm("ALL_APPEND"), all]), op_meson([]),
  ]))
  let stop = seq([
    rw([@pair.thm("PAIR_EQ")]), strip, subst_vars(), rw([reversed]), op_meson([]),
  ])
  let next = seq([
    @tactics.first_assum(h => @tactics.strip_assume_tac(@drule.match_mp(thm("allocation_decode_move_sound"))(h))),
    @tactics.disch_then(h => @tactics.first_assum(ih => @tactics.mp_tac(@drule.match_mp(ih)(h)))),
    @simp.asm_rewrite_tac(@list.List([thm("allocation_expand_moves_cons"), wf, all])), op_meson([]),
  ])
  let scan = thm("allocation_extract_moves_rec")
  let result = "∀ mv : Allocation_moves, ∀ b' : Ltl_bblock, "
  lemma("allocation_extract_moves_rec_sound", (
    #|∀ ext : Bool, ∀ b : Ltl_bblock, ∀ accu : Allocation_moves,
    $|\{result}allocation_extract_moves_rec(ext, accu, b) == (mv, b') →
    #|  allocation_wf_moves(accu) → allocation_wf_moves(mv) &&
    #|  allocation_expand_moves(REVERSE(accu), b) == allocation_expand_moves(mv, b')
  ), seq([
    @tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
      seq([gens, rw([scan]), stop]),
      seq([
        gens, rw([scan]),
        @tactics.thenl(kildall_split("allocation_decode_move((ext : Bool), (h : Ltl_instruction))", "option"),
          @list.List([stop, next].map(tac => seq([@simp.asm_rewrite_tac(@list.List([])), tac])))),
      ]),
    ])),
  ]))
  let induction = thm("allocation_extract_moves_rec_sound")
  for (name, ext) in [("allocation_extract_moves", "F"), ("allocation_extract_moves_ext", "T")] {
    let sound = @bool.specl(@list.List([
      @common.tm(ext), @common.tm("(b : Ltl_bblock)"), @common.tm("(NIL : Allocation_moves)"),
    ]), induction)
    lemma(name + "_sound", "∀ b : Ltl_bblock, " + result + (
      $|\{name}(NIL, b) == (mv, b') → allocation_wf_moves(mv) && b == allocation_expand_moves(mv, b')
    ), seq([
      @tactics.gen_tac, @tactics.mp_tac(sound), rw([thm(name), wf, all, expand, rev, map, append]),
    ]))
  }
  lemma("allocation_check_succ_sound", (
    #|∀ s : Positive, ∀ b : Ltl_bblock, allocation_check_succ(s, b) →
    #|  (∃ k : Ltl_bblock, b == CONS(Lbranch(s), k))
  ), seq([
    gens, cases_on("b", "Ltl_bblock", "list"), rw([thm("allocation_check_succ")]),
    cases_on("a0", "Ltl_instruction", "ltl_instruction"), rw([]), op_meson([]),
  ]))
}

// Closed RTL/LTL block computations from CompCert v3.18, Allocation.v.
// See allocation.mbt for the license.

///|
fn allocation_pair_rules() -> Array[@kernel.Thm] raise {
  [
    "allocation_pair_codes", "allocation_pair_step", "allocation_pair_at", "allocation_pair_entrypoints",
    "allocation_pair_instr_block", "allocation_pair_iop_block", "allocation_pair_extract", "allocation_pair_exit",
    "allocation_extract_moves_ext", "allocation_extract_moves_rec", "allocation_decode_move",
    "allocation_classify_operation", "allocation_check_succ", "is_move_operation",
    "rtl_fn_code", "ltl_fn_code", "rtl_fn_entrypoint", "ltl_fn_entrypoint",
    "ptree_fold", "ptree_fold'", "prev", "prev_append", "ptree_get", "ptree_get'",
    "ptree_set", "ptree_set'", "ptree_set0", "ptree_empty",
  ].map(@compcert_backend.thm) + [
    @lists.thm("REVERSE"), @lists.thm("APPEND"), @ind_types.distinctness("operation"),
    @ind_types.distinctness("positive"), @ind_types.injectivity("positive"), @ind_types.distinctness("memory_chunk"),
    @ind_types.injectivity("signature"), @ind_types.distinctness("xtype"), @ind_types.injectivity("list"),
  ]
}

///|
fn allocation_pair_check(goals : Array[String]) -> Unit raise {
  @compcert_backend.load()
  let rules = allocation_pair_rules()
  let proof = @tactics.prove(@common.tm(goals.join(" && ")), @simp.rewrite_tac(@list.List(rules)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

///|
test "Allocation preserves move order across a spill, a reload and a register copy" {
  let slot = "Local, int_of_num(0), Tint"
  let moves = "Lsetstack(R5, \{slot}), Lgetstack(\{slot}, R6), Lop(Omove, [R6], R7)"
  let expected = "Alloc_MV(R(R5), S(\{slot})), Alloc_MV(S(\{slot}), R(R6)), Alloc_MV(R(R6), R(R7))"
  allocation_pair_check([
    "allocation_pair_instr_block(Inop(XH), [\{moves}, Lbranch(XH)]) == SOME(Alloc_BSnop([\{expected}], XH))",
    "allocation_pair_instr_block(Iop(Omove, [XH], XO(XH), XH), [Lbranch(XH)]) == SOME(Alloc_BSmove(XH, XO(XH), NIL, XH))",
  ])
}

///|
test "Allocation distinguishes live and dead operations and rejects changed opcodes or edges" {
  let args = "[XH, XO(XH)], XI(XH)"
  let pair = (block : String) => "allocation_pair_instr_block(Iop(Oadd, \{args}, XH), [\{block}])"
  let slot = "Local, int_of_num(0), Tint"
  let add = "Lgetstack(\{slot}, R6), Lop(Oadd, [R5, R6], R7), Lsetstack(R7, \{slot})"
  let before = "[Alloc_MV(S(\{slot}), R(R6))]"
  let after = "[Alloc_MV(R(R7), S(\{slot}))]"
  allocation_pair_check([
    pair(add + ", Lbranch(XH)") + " == SOME(Alloc_BSop(Oadd, \{args}, \{before}, [R5, R6], R7, \{after}, XH))",
    pair("Lbranch(XH)") + " == SOME(Alloc_BSopdead(Oadd, \{args}, NIL, XH))",
    pair("Lop(Osub, [R5, R6], R7), Lbranch(XH)") + " == NONE",
    pair(add + ", Lbranch(XO(XH))") + " == NONE",
    pair(add) + " == NONE",
  ])
}

///|
test "Allocation checks 64-bit loads and forbids deleting stores" {
  let args = "Ainstack(integers_zero), NIL"
  let load = "Iload(Mint64, \{args}, XH, XO(XH))"
  let store = "Istore(Mint64, \{args}, XH, XO(XH))"
  let exit = "Lbranch(XO(XH))"
  allocation_pair_check([
    "allocation_pair_instr_block(\{load}, [Lload(Mint64, \{args}, R5), \{exit}]) == " +
      "SOME(Alloc_BSload(Mint64, \{args}, XH, NIL, NIL, R5, NIL, XO(XH)))",
    "allocation_pair_instr_block(\{load}, [Lload(Mint32, \{args}, R5), \{exit}]) == NONE",
    "allocation_pair_instr_block(\{load}, [\{exit}]) == SOME(Alloc_BSloaddead(Mint64, \{args}, XH, NIL, XO(XH)))",
    "allocation_pair_instr_block(\{store}, [Lstore(Mint64, \{args}, R5), \{exit}]) == " +
      "SOME(Alloc_BSstore(Mint64, \{args}, XH, NIL, NIL, R5, XO(XH)))",
    "allocation_pair_instr_block(\{store}, [\{exit}]) == NONE",
  ])
}

///|
test "Allocation checks call signatures and recognizes extended moves around calls" {
  let sg = "Mksignature([Xlong], Xlong, cc_default)"
  let callee = "INR(XI(XH))"
  let call = "Icall(\{sg}, \{callee}, [XH], XO(XH), XH)"
  let tail = "Itailcall(\{sg}, INL(XH), [XO(XH)])"
  let make = "Lop(Omakelong, [R5, R6], R10)"
  let block = "[\{make}, Lcall(\{sg}, \{callee}), Lop(Olowlong, [R10], R5), Lbranch(XH)]"
  let wrong = "Mksignature([Xlong], Xint, cc_default)"
  allocation_pair_check([
    "allocation_pair_instr_block(\{call}, \{block}) == SOME(Alloc_BScall(\{sg}, \{callee}, [XH], XO(XH), " +
      "[Alloc_MVmakelong(R5, R6, R10)], \{callee}, [Alloc_MVlowlong(R10, R5)], XH))",
    "allocation_pair_instr_block(\{tail}, [Ltailcall(\{sg}, INL(R5))]) == " +
      "SOME(Alloc_BStailcall(\{sg}, INL(XH), [XO(XH)], NIL, INL(R5)))",
    "allocation_pair_instr_block(\{tail}, [Ltailcall(\{wrong}, INL(R5))]) == NONE",
    "allocation_pair_instr_block(Inop(XH), [\{make}, Lbranch(XH)]) == NONE",
  ])
}

///|
test "Allocation preserves builtin operands and checks branch and jump table order" {
  let builtin = "EF_vstore(Mint32), [BA(XH), BA(XO(XH))], BR_none"
  let args = "[BA(R(R5)), BA(R(R6))], BR_none"
  let edges = "XH, XO(XH)"
  let cond = "Icond(Ccomp(Ceq), [XH, XO(XH)], \{edges})"
  let table = "Ijumptable(XH, [\{edges}])"
  allocation_pair_check([
    "allocation_pair_instr_block(Ibuiltin(\{builtin}, XH), [Lbuiltin(EF_vstore(Mint32), \{args}), Lbranch(XH)]) == " +
      "SOME(Alloc_BSbuiltin(\{builtin}, NIL, \{args}, NIL, XH))",
    "allocation_pair_instr_block(\{cond}, [Lcond(Ccomp(Ceq), [R5, R6], \{edges})]) == " +
      "SOME(Alloc_BScond(Ccomp(Ceq), [XH, XO(XH)], NIL, [R5, R6], \{edges}))",
    "allocation_pair_instr_block(\{cond}, [Lcond(Ccomp(Ceq), [R5, R6], XO(XH), XH)]) == NONE",
    "allocation_pair_instr_block(\{table}, [Ljumptable(R5, [\{edges}])]) == SOME(Alloc_BSjumptable(XH, NIL, R5, [\{edges}]))",
    "allocation_pair_instr_block(\{table}, [Ljumptable(R5, [XO(XH), XH])]) == NONE",
  ])
}

///|
test "Allocation accepts extended moves at entry only with the right destination" {
  let sig = "Mksignature([Xlong], Xlong, cc_default)"
  let rtl = "Mkfunction(\{sig}, [XH], int_of_num(0), Nodes(Node010(Ireturn(SOME(XH)))), XH)"
  let entry = (edge : String) => {
    let moves = "Lop(Olowlong, [R10], R5), Lop(Ohighlong, [R10], R6)"
    let ret = "Lop(Omakelong, [R6, R5], R10), Lreturn"
    let code = "Nodes(Node110(Node010([\{moves}, Lbranch(\{edge})]), [\{ret}]))"
    "Ltl_Mkfunction(\{sig}, int_of_num(0), \{code}, XO(XH))"
  }
  let ltl = entry("XH")
  allocation_pair_check([
    "allocation_pair_entrypoints(\{rtl}, \{ltl}) == SOME([Alloc_MVlowlong(R10, R5), Alloc_MVhighlong(R10, R6)])",
    "allocation_pair_entrypoints(\{rtl}, \{entry("XO(XH)")}) == NONE",
    "ptree_get(XH, allocation_pair_codes(\{rtl}, \{ltl})) == SOME(Alloc_BSreturn(SOME(XH), [Alloc_MVmakelong(R6, R5, R10)]))",
    "ptree_get(XO(XH), allocation_pair_codes(\{rtl}, \{ltl})) == NONE",
  ])
}

///|
test "Allocation keeps a matched node when other blocks disagree or are absent" {
  let src = "Nodes(Node111(Node010(Inop(XH)), Ireturn(SOME(XH)), Node010(Inop(XH))))"
  let dst = "Nodes(Node110(Node010([Lbranch(XO(XH))]), [Lreturn]))"
  let rtl = "Mkfunction(signature_main, NIL, int_of_num(0), \{src}, XO(XH))"
  let ltl = "Ltl_Mkfunction(signature_main, int_of_num(0), \{dst}, XI(XH))"
  let shapes = "allocation_pair_codes(\{rtl}, \{ltl})"
  allocation_pair_check([
    "ptree_get(XH, \{shapes}) == SOME(Alloc_BSreturn(SOME(XH), NIL))",
    "ptree_get(XO(XH), \{shapes}) == NONE",
    "ptree_get(XI(XH), \{shapes}) == NONE",
    "allocation_pair_entrypoints(\{rtl}, \{ltl}) == NONE",
  ])
}

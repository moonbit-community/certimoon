// CompCert v3.18, backend/Allocation.v lines 187–360, by Xavier Leroy.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// RV64 has archi_splitlong = false. Only a move has special treatment in
// Iop, and a 64-bit load or store stays a single instruction. pair_extract
// parses a move prefix and passes its result to a continuation. pair_exit
// additionally checks the following branch. Their soundness lemmas expose
// the moves and the unconsumed code. pair_codes specializes PTree.combine
// to a fold over RTL bindings, inserting only successful matches using
// pair_at and pair_step. pair_codes_some proves the lookup law.

///|
fn define_allocation_pair() -> Unit raise {
  def("allocation_pair_extract", (
    #|∀ ext : Bool, ∀ b : Ltl_bblock, ∀ cont : (Allocation_moves, Ltl_bblock) -> Option[Allocation_block_shape],
    #|allocation_pair_extract(ext, b, cont) ==
    #|  (match allocation_extract_moves_rec(ext, NIL, b) { (mv, tail) => cont(mv, tail) })
  ))
  def("allocation_pair_exit", (
    #|∀ ext : Bool, ∀ s : Positive, ∀ b : Ltl_bblock, ∀ build : (Allocation_moves) -> Allocation_block_shape,
    #|allocation_pair_exit(ext, s, b, build) ==
    #|  allocation_pair_extract(ext, b, (mv : Allocation_moves) => (tail : Ltl_bblock) =>
    #|    if allocation_check_succ(s, tail) { SOME(build(mv)) } else { NONE })
  ))
  def("allocation_pair_iop_block", (
    #|∀ op : Operation, ∀ args : List[Positive], ∀ res : Positive, ∀ s : Positive, ∀ b : Ltl_bblock,
    #|allocation_pair_iop_block(op, args, res, s, b) ==
    #|  allocation_pair_extract(F, b, (mv1 : Allocation_moves) => (b1 : Ltl_bblock) =>
    #|    match b1 {
    #|      CONS(Lop(op', args', res'), b2) =>
    #|        if op == op' {
    #|          allocation_pair_exit(F, s, b2, (mv2 : Allocation_moves) =>
    #|            Alloc_BSop(op, args, res, mv1, args', res', mv2, s))
    #|        } else { NONE };
    #|      other =>
    #|        if allocation_check_succ(s, b1) { SOME(Alloc_BSopdead(op, args, res, mv1, s)) } else { NONE }
    #|    })
  ))
  def("allocation_pair_instr_block", (
    #|∀ i : Rtl_instruction, ∀ b : Ltl_bblock, allocation_pair_instr_block(i, b) ==
    #|  (match i {
    #|    Inop(s) => allocation_pair_exit(F, s, b, (mv : Allocation_moves) => Alloc_BSnop(mv, s));
    #|    Iop(op, args, res, s) =>
    #|      match allocation_classify_operation(op, args) {
    #|        Alloc_Omove(arg) => allocation_pair_exit(F, s, b, (mv : Allocation_moves) => Alloc_BSmove(arg, res, mv, s));
    #|        other => allocation_pair_iop_block(op, args, res, s, b)
    #|      };
    #|    Iload(chunk, addr, args, dst, s) =>
    #|      allocation_pair_extract(F, b, (mv1 : Allocation_moves) => (b1 : Ltl_bblock) =>
    #|        match b1 {
    #|          CONS(Lload(chunk', addr', args', dst'), b2) =>
    #|            if chunk == chunk' && addr == addr' {
    #|              allocation_pair_exit(F, s, b2, (mv2 : Allocation_moves) =>
    #|                Alloc_BSload(chunk, addr, args, dst, mv1, args', dst', mv2, s))
    #|            } else { NONE };
    #|          other =>
    #|            if allocation_check_succ(s, b1) { SOME(Alloc_BSloaddead(chunk, addr, args, dst, mv1, s)) } else { NONE }
    #|        });
    #|    Istore(chunk, addr, args, src, s) =>
    #|      allocation_pair_extract(F, b, (mv1 : Allocation_moves) => (b1 : Ltl_bblock) =>
    #|        match b1 {
    #|          CONS(Lstore(chunk', addr', args', src'), b2) =>
    #|            if chunk == chunk' && addr == addr' && allocation_check_succ(s, b2) {
    #|              SOME(Alloc_BSstore(chunk, addr, args, src, mv1, args', src', s))
    #|            } else { NONE };
    #|          other => NONE
    #|        });
    #|    Icall(sg, ros, args, res, s) =>
    #|      allocation_pair_extract(T, b, (mv1 : Allocation_moves) => (b1 : Ltl_bblock) =>
    #|        match b1 {
    #|          CONS(Lcall(sg', ros'), b2) =>
    #|            if sg == sg' {
    #|              allocation_pair_exit(T, s, b2, (mv2 : Allocation_moves) =>
    #|                Alloc_BScall(sg, ros, args, res, mv1, ros', mv2, s))
    #|            } else { NONE };
    #|          other => NONE
    #|        });
    #|    Itailcall(sg, ros, args) =>
    #|      allocation_pair_extract(T, b, (mv1 : Allocation_moves) => (b1 : Ltl_bblock) =>
    #|        match b1 {
    #|          CONS(Ltailcall(sg', ros'), b2) =>
    #|            if sg == sg' { SOME(Alloc_BStailcall(sg, ros, args, mv1, ros')) } else { NONE };
    #|          other => NONE
    #|        });
    #|    Ibuiltin(ef, args, res, s) =>
    #|      allocation_pair_extract(F, b, (mv1 : Allocation_moves) => (b1 : Ltl_bblock) =>
    #|        match b1 {
    #|          CONS(Lbuiltin(ef', args', res'), b2) =>
    #|            if ef == ef' {
    #|              allocation_pair_exit(F, s, b2, (mv2 : Allocation_moves) =>
    #|                Alloc_BSbuiltin(ef, args, res, mv1, args', res', mv2, s))
    #|            } else { NONE };
    #|          other => NONE
    #|        });
    #|    Icond(cond, args, s1, s2) =>
    #|      allocation_pair_extract(F, b, (mv1 : Allocation_moves) => (b1 : Ltl_bblock) =>
    #|        match b1 {
    #|          CONS(Lcond(cond', args', s1', s2'), b2) =>
    #|            if cond == cond' && s1 == s1' && s2 == s2' { SOME(Alloc_BScond(cond, args, mv1, args', s1, s2)) }
    #|            else { NONE };
    #|          other => NONE
    #|        });
    #|    Ijumptable(arg, tbl) =>
    #|      allocation_pair_extract(F, b, (mv1 : Allocation_moves) => (b1 : Ltl_bblock) =>
    #|        match b1 {
    #|          CONS(Ljumptable(arg', tbl'), b2) =>
    #|            if tbl == tbl' { SOME(Alloc_BSjumptable(arg, mv1, arg', tbl)) } else { NONE };
    #|          other => NONE
    #|        });
    #|    Ireturn(arg) =>
    #|      allocation_pair_extract(T, b, (mv1 : Allocation_moves) => (b1 : Ltl_bblock) =>
    #|        match b1 { CONS(Lreturn, b2) => SOME(Alloc_BSreturn(arg, mv1)); other => NONE })
    #|  })
  ))
  def("allocation_pair_at", (
    #|∀ f2 : Ltl_function, ∀ pc : Positive, ∀ i : Rtl_instruction,
    #|allocation_pair_at(f2, pc, i) ==
    #|  (match ptree_get(pc, ltl_fn_code(f2)) { NONE => NONE; SOME(b) => allocation_pair_instr_block(i, b) })
  ))
  def("allocation_pair_step", (
    #|∀ f2 : Ltl_function, ∀ shapes : Ptree_tree[Allocation_block_shape], ∀ pc : Positive, ∀ i : Rtl_instruction,
    #|allocation_pair_step(f2, shapes, pc, i) ==
    #|  (match allocation_pair_at(f2, pc, i) { NONE => shapes; SOME(sh) => ptree_set(pc, sh, shapes) })
  ))
  def("allocation_pair_codes", (
    #|∀ f1 : Rtl_function, ∀ f2 : Ltl_function, allocation_pair_codes(f1, f2) ==
    #|  ptree_fold(allocation_pair_step(f2), rtl_fn_code(f1), ptree_empty)
  ))
  def("allocation_pair_entrypoints", (
    #|∀ f1 : Rtl_function, ∀ f2 : Ltl_function, allocation_pair_entrypoints(f1, f2) ==
    #|  (match ptree_get(ltl_fn_entrypoint(f2), ltl_fn_code(f2)) {
    #|    NONE => NONE;
    #|    SOME(b) =>
    #|      match allocation_extract_moves_ext(NIL, b) {
    #|        (mv, b1) => if allocation_check_succ(rtl_fn_entrypoint(f1), b1) { SOME(mv) } else { NONE }
    #|      }
    #|  })
  ))
}

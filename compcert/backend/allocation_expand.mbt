// CompCert v3.18, backend/Allocproof.v, expand_block_shape.
// See allocation.mbt for the license.
//
// The twenty rules follow the Coq constructor order. In particular the
// split-load rules precede the dead load. The archi_splitlong premises
// make the split cases unreachable on RV64.

///|
fn define_allocation_expand() -> Unit raise {
  let wf = "allocation_wf_moves(mv)"
  let wf1 = "allocation_wf_moves(mv1)"
  let wf2 = "\{wf1} && allocation_wf_moves(mv2)"
  let wf3 = "\{wf2} && allocation_wf_moves(mv3)"
  let offset = "archi_splitlong && offset_addressing(addr, int_of_num(4)) == SOME(addr2)"
  let branch = "CONS(Lbranch(s), k)"
  let skip = "allocation_expand_moves(mv, \{branch})"
  let step = (mv : String, instr : String, tail : String) =>
    "allocation_expand_moves(\{mv}, CONS(\{instr}, \{tail}))"
  let one = (instr : String) => step("mv1", instr, "allocation_expand_moves(mv2, \{branch})")
  let last = (instr : String) => step("mv", instr, "k")
  let load2 = step("mv2", "Lload(Mint32, addr2, args2', dst2')", "allocation_expand_moves(mv3, \{branch})")
  let store2 = step("mv2", "Lstore(Mint32, addr2, args2', src2')", branch)
  let rule = (pre : String, shape : String, instr : String, block : String) =>
    "\{pre} → allocation_expand_block_shape(Alloc_BS\{shape}, \{instr}, \{block})"
  relation("allocation_expand_block_shape", "(Allocation_block_shape, Rtl_instruction, Ltl_bblock) -> Bool", [
    rule(wf, "nop(mv, s)", "Inop(s)", skip),
    rule(wf, "move(src, dst, mv, s)", "Iop(Omove, CONS(src, NIL), dst, s)", skip),
    rule("\{wf} && archi_splitlong", "makelong(src1, src2, dst, mv, s)",
      "Iop(Omakelong, CONS(src1, CONS(src2, NIL)), dst, s)", skip),
    rule("\{wf} && archi_splitlong", "lowlong(src, dst, mv, s)",
      "Iop(Olowlong, CONS(src, NIL), dst, s)", skip),
    rule("\{wf} && archi_splitlong", "highlong(src, dst, mv, s)",
      "Iop(Ohighlong, CONS(src, NIL), dst, s)", skip),
    rule(wf2, "op(op, args, res, mv1, args', res', mv2, s)", "Iop(op, args, res, s)",
      one("Lop(op, args', res')")),
    rule(wf, "opdead(op, args, res, mv, s)", "Iop(op, args, res, s)", skip),
    rule(wf2, "load(chunk, addr, args, dst, mv1, args', dst', mv2, s)",
      "Iload(chunk, addr, args, dst, s)", one("Lload(chunk, addr, args', dst')")),
    rule("\{wf3} && \{offset}", "load2(addr, addr2, args, dst, mv1, args1', dst1', mv2, args2', dst2', mv3, s)",
      "Iload(Mint64, addr, args, dst, s)", step("mv1", "Lload(Mint32, addr, args1', dst1')", load2)),
    rule("\{wf2} && archi_splitlong", "load2_1(addr, args, dst, mv1, args', dst', mv2, s)",
      "Iload(Mint64, addr, args, dst, s)", one("Lload(Mint32, addr, args', dst')")),
    rule("\{wf2} && \{offset}", "load2_2(addr, addr2, args, dst, mv1, args', dst', mv2, s)",
      "Iload(Mint64, addr, args, dst, s)", one("Lload(Mint32, addr2, args', dst')")),
    rule(wf, "loaddead(chunk, addr, args, dst, mv, s)", "Iload(chunk, addr, args, dst, s)", skip),
    rule(wf1, "store(chunk, addr, args, src, mv1, args', src', s)", "Istore(chunk, addr, args, src, s)",
      step("mv1", "Lstore(chunk, addr, args', src')", branch)),
    rule("\{wf2} && \{offset}", "store2(addr, addr2, args, src, mv1, args1', src1', mv2, args2', src2', s)",
      "Istore(Mint64, addr, args, src, s)", step("mv1", "Lstore(Mint32, addr, args1', src1')", store2)),
    rule(wf2, "call(sg, ros, args, res, mv1, ros', mv2, s)", "Icall(sg, ros, args, res, s)",
      one("Lcall(sg, ros')")),
    rule(wf, "tailcall(sg, ros, args, mv, ros')", "Itailcall(sg, ros, args)", last("Ltailcall(sg, ros')")),
    rule(wf2, "builtin(ef, args, res, mv1, args', res', mv2, s)", "Ibuiltin(ef, args, res, s)",
      one("Lbuiltin(ef, args', res')")),
    rule(wf, "cond(cond, args, mv, args', s1, s2)", "Icond(cond, args, s1, s2)",
      last("Lcond(cond, args', s1, s2)")),
    rule(wf, "jumptable(arg, mv, arg', tbl)", "Ijumptable(arg, tbl)", last("Ljumptable(arg', tbl)")),
    rule(wf, "return(optarg, mv)", "Ireturn(optarg)", last("Lreturn")),
  ])
}

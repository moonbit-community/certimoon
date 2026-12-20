// CompCert v3.18, backend/Allocation.v and backend/Allocproof.v,
// by Xavier Leroy, INRIA Paris-Rocquencourt. Copyright INRIA.
// Distributed under the INRIA Non-Commercial License Agreement. See LICENSE.
//
// This file and allocation_pair.mbt cover Allocation.v through
// pair_entrypoints. The other allocation_*.mbt files cover ordered
// equation sets, substitutions, builtins, calling conventions and the
// backward analysis. The validator takes an external allocator as a
// parameter. The proofs through Allocproof.v:1779 recover the analysis,
// entry and block witnesses for any candidate it accepts.
//
// This is the RV64 configuration. It omits the RV32-only split load
// proof and the 32-bit argument conversion lemmas. The makelong move
// lemma explicitly excludes pointers in the affected equations, since
// RV64 Tlong includes pointers. CompCert disables this move on RV64.
// allocation_simulation.mbt proves the whole-program forward simulation
// by a nonempty sequence of LTL steps per RTL transition.
//
// The Alloc_ prefix keeps the constructors distinct from RTL and LTL.
// The indices on operation_kind become a theorem about classification.
// Both move parsers use the same reversed accumulator. The flag on the
// shared decoder selects the extended parser's 64-bit operations.

///|
fn define_allocation_moves() -> Unit raise {
  datatype("allocation_move", (
    #|enum Allocation_move {
    #|  Alloc_MV(Loc, Loc);
    #|  Alloc_MVmakelong(Mreg, Mreg, Mreg);
    #|  Alloc_MVlowlong(Mreg, Mreg);
    #|  Alloc_MVhighlong(Mreg, Mreg)
    #|}
  ))
  @preterm.new_type_abbrev("allocation_moves", @term_syntax.parse_type("List[Allocation_move]"))
  datatype("allocation_block_shape", (
    #|enum Allocation_block_shape {
    #|  Alloc_BSnop(Allocation_moves, Positive);
    #|  Alloc_BSmove(Positive, Positive, Allocation_moves, Positive);
    #|  Alloc_BSmakelong(Positive, Positive, Positive, Allocation_moves, Positive);
    #|  Alloc_BSlowlong(Positive, Positive, Allocation_moves, Positive);
    #|  Alloc_BShighlong(Positive, Positive, Allocation_moves, Positive);
    #|  Alloc_BSop(Operation, List[Positive], Positive, Allocation_moves, List[Mreg], Mreg,
    #|    Allocation_moves, Positive);
    #|  Alloc_BSopdead(Operation, List[Positive], Positive, Allocation_moves, Positive);
    #|  Alloc_BSload(Memory_chunk, Addressing, List[Positive], Positive,
    #|    Allocation_moves, List[Mreg], Mreg, Allocation_moves, Positive);
    #|  Alloc_BSloaddead(Memory_chunk, Addressing, List[Positive], Positive, Allocation_moves, Positive);
    #|  Alloc_BSload2(Addressing, Addressing, List[Positive], Positive,
    #|    Allocation_moves, List[Mreg], Mreg, Allocation_moves, List[Mreg], Mreg, Allocation_moves, Positive);
    #|  Alloc_BSload2_1(Addressing, List[Positive], Positive, Allocation_moves,
    #|    List[Mreg], Mreg, Allocation_moves, Positive);
    #|  Alloc_BSload2_2(Addressing, Addressing, List[Positive], Positive, Allocation_moves,
    #|    List[Mreg], Mreg, Allocation_moves, Positive);
    #|  Alloc_BSstore(Memory_chunk, Addressing, List[Positive], Positive,
    #|    Allocation_moves, List[Mreg], Mreg, Positive);
    #|  Alloc_BSstore2(Addressing, Addressing, List[Positive], Positive,
    #|    Allocation_moves, List[Mreg], Mreg, Allocation_moves, List[Mreg], Mreg, Positive);
    #|  Alloc_BScall(Signature, Sum[Positive, Positive], List[Positive], Positive,
    #|    Allocation_moves, Sum[Mreg, Positive], Allocation_moves, Positive);
    #|  Alloc_BStailcall(Signature, Sum[Positive, Positive], List[Positive],
    #|    Allocation_moves, Sum[Mreg, Positive]);
    #|  Alloc_BSbuiltin(External_function, List[Builtin_arg[Positive]], Builtin_res[Positive],
    #|    Allocation_moves, List[Builtin_arg[Loc]], Builtin_res[Mreg], Allocation_moves, Positive);
    #|  Alloc_BScond(Condition, List[Positive], Allocation_moves, List[Mreg], Positive, Positive);
    #|  Alloc_BSjumptable(Positive, Allocation_moves, Mreg, List[Positive]);
    #|  Alloc_BSreturn(Option[Positive], Allocation_moves)
    #|}
  ))
  datatype("allocation_operation_kind", (
    #|enum Allocation_operation_kind {
    #|  Alloc_Omove(A);
    #|  Alloc_Omakelong(A, A);
    #|  Alloc_Olowlong(A);
    #|  Alloc_Ohighlong(A);
    #|  Alloc_other(Operation, List[A])
    #|}
  ))
  def("allocation_classify_operation", (
    #|∀ op : Operation, ∀ args : List[A], allocation_classify_operation(op, args) ==
    #|  (match args {
    #|    CONS(x, NIL) =>
    #|      if op == Omove { Alloc_Omove(x) }
    #|      else if op == Olowlong { Alloc_Olowlong(x) }
    #|      else if op == Ohighlong { Alloc_Ohighlong(x) }
    #|      else { Alloc_other(op, args) };
    #|    CONS(x, CONS(y, NIL)) =>
    #|      if op == Omakelong { Alloc_Omakelong(x, y) } else { Alloc_other(op, args) };
    #|    other => Alloc_other(op, args)
    #|  })
  ))
  def("allocation_decode_move", (
    #|∀ ext : Bool, ∀ i : Ltl_instruction, allocation_decode_move(ext, i) ==
    #|  (match i {
    #|    Lgetstack(sl, ofs, ty, dst) => SOME(Alloc_MV(S(sl, ofs, ty), R(dst)));
    #|    Lsetstack(src, sl, ofs, ty) => SOME(Alloc_MV(R(src), S(sl, ofs, ty)));
    #|    Lop(op, args, res) =>
    #|      if ext {
    #|        match allocation_classify_operation(op, args) {
    #|          Alloc_Omove(arg) => SOME(Alloc_MV(R(arg), R(res)));
    #|          Alloc_Omakelong(hi, lo) => SOME(Alloc_MVmakelong(hi, lo, res));
    #|          Alloc_Olowlong(arg) => SOME(Alloc_MVlowlong(arg, res));
    #|          Alloc_Ohighlong(arg) => SOME(Alloc_MVhighlong(arg, res));
    #|          Alloc_other(op', args') => NONE
    #|        }
    #|      } else {
    #|        match is_move_operation(op, args) {
    #|          SOME(arg) => SOME(Alloc_MV(R(arg), R(res)));
    #|          NONE => NONE
    #|        }
    #|      };
    #|    other => NONE
    #|  })
  ))
  rec_def("allocation_extract_moves_rec", @ind_types.thm("list_RECURSION"), (
    #|(allocation_extract_moves_rec : (Bool, Allocation_moves, Ltl_bblock) -> (Allocation_moves, Ltl_bblock))
    #|  (ext, accu, NIL) == (REVERSE(accu), NIL) &&
    #|allocation_extract_moves_rec(ext, accu, CONS(i, b)) ==
    #|  (match allocation_decode_move(ext, i) {
    #|    SOME(m) => allocation_extract_moves_rec(ext, CONS(m, accu), b);
    #|    NONE => (REVERSE(accu), CONS(i, b))
    #|  })
  ))
  for (name, ext) in [("allocation_extract_moves", "F"), ("allocation_extract_moves_ext", "T")] {
    def(name, (
      $|∀ accu : Allocation_moves, ∀ b : Ltl_bblock, \{name}(accu, b) ==
      $|  allocation_extract_moves_rec(\{ext}, accu, b)
    ))
  }
  def("allocation_check_succ", (
    #|∀ s : Positive, ∀ b : Ltl_bblock, allocation_check_succ(s, b) ==
    #|  (match b { CONS(Lbranch(s'), k) => s == s'; other => F })
  ))
  def("allocation_expand_move", (
    #|∀ m : Allocation_move, allocation_expand_move(m) ==
    #|  (match m {
    #|    Alloc_MV(R(src), R(dst)) => Lop(Omove, CONS(src, NIL), dst);
    #|    Alloc_MV(S(sl, ofs, ty), R(dst)) => Lgetstack(sl, ofs, ty, dst);
    #|    Alloc_MV(R(src), S(sl, ofs, ty)) => Lsetstack(src, sl, ofs, ty);
    #|    Alloc_MV(S(sl, ofs, ty), S(sl', ofs', ty')) => Lreturn;
    #|    Alloc_MVmakelong(hi, lo, dst) => Lop(Omakelong, CONS(hi, CONS(lo, NIL)), dst);
    #|    Alloc_MVlowlong(src, dst) => Lop(Olowlong, CONS(src, NIL), dst);
    #|    Alloc_MVhighlong(src, dst) => Lop(Ohighlong, CONS(src, NIL), dst)
    #|  })
  ))
  def("allocation_expand_moves", (
    #|∀ mv : Allocation_moves, ∀ k : Ltl_bblock, allocation_expand_moves(mv, k) ==
    #|  APPEND(MAP(allocation_expand_move, mv), k)
  ))
  def("allocation_wf_move", (
    #|∀ m : Allocation_move, allocation_wf_move(m) ==
    #|  (match m { Alloc_MV(S(sl, ofs, ty), S(sl', ofs', ty')) => F; other => T })
  ))
  def("allocation_wf_moves", (
    #|∀ mv : Allocation_moves, allocation_wf_moves(mv) == ALL(allocation_wf_move, mv)
  ))
}

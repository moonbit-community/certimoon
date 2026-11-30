// CompCert's backend/Renumber.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. The section variable pnum is an explicit first argument.
// Coq's local let-binding in transf_function is a HOL lambda application.

///|
fn define_renumber() -> Unit raise {
  def(
    "renumber_renum_pc", "∀ pnum : Ptree_tree[Positive], ∀ pc : Positive, renumber_renum_pc(pnum, pc) == (match ptree_get(pc, pnum) { SOME(pc1) => pc1; NONE => XH })",
  )
  def(
    "renumber_renum_instr",
    (
      #|∀ pnum : Ptree_tree[Positive], ∀ i : Rtl_instruction, renumber_renum_instr(pnum, i) == (match i {
      #|  Inop(s) => Inop(renumber_renum_pc(pnum, s));
      #|  Iop(op, args, res, s) => Iop(op, args, res, renumber_renum_pc(pnum, s));
      #|  Iload(chunk, addr, args, res, s) => Iload(chunk, addr, args, res, renumber_renum_pc(pnum, s));
      #|  Istore(chunk, addr, args, src, s) => Istore(chunk, addr, args, src, renumber_renum_pc(pnum, s));
      #|  Icall(sg, ros, args, res, s) => Icall(sg, ros, args, res, renumber_renum_pc(pnum, s));
      #|  Itailcall(sg, ros, args) => i;
      #|  Ibuiltin(ef, args, res, s) => Ibuiltin(ef, args, res, renumber_renum_pc(pnum, s));
      #|  Icond(cond, args, s1, s2) => Icond(cond, args, renumber_renum_pc(pnum, s1), renumber_renum_pc(pnum, s2));
      #|  Ijumptable(arg, tbl) => Ijumptable(arg, MAP(renumber_renum_pc(pnum), tbl));
      #|  Ireturn(optarg) => i
      #|})
    ),
  )
  let code = "Ptree_tree[Rtl_instruction]"
  def(
    "renumber_renum_node",
    "∀ pnum : Ptree_tree[Positive], ∀ c : \{code}, ∀ pc : Positive, ∀ i : Rtl_instruction, renumber_renum_node(pnum, c, pc, i) == (match ptree_get(pc, pnum) { NONE => c; SOME(pc1) => ptree_set(pc1, renumber_renum_instr(pnum, i), c) })",
  )
  def(
    "renumber_renum_cfg",
    "∀ pnum : Ptree_tree[Positive], ∀ c : \{code}, renumber_renum_cfg(pnum, c) == ptree_fold(renumber_renum_node(pnum), c, ptree_empty)",
  )
  def(
    "renumber_transf_function", "∀ f : Rtl_function, renumber_transf_function(f) == ((pnum : Ptree_tree[Positive]) => Mkfunction(rtl_fn_sig(f), rtl_fn_params(f), rtl_fn_stacksize(f), renumber_renum_cfg(pnum, rtl_fn_code(f)), renumber_renum_pc(pnum, rtl_fn_entrypoint(f))))(postorder_postorder(rtl_successors_map(f), rtl_fn_entrypoint(f)))",
  )
  def(
    "renumber_transf_fundef", "∀ fd : Fundef[Rtl_function], renumber_transf_fundef(fd) == transf_fundef(renumber_transf_function, fd)",
  )
  def(
    "renumber_transf_program", "∀ p : Program[Fundef[Rtl_function], Unit], renumber_transf_program(p) == transform_program(renumber_transf_fundef, p)",
  )
}

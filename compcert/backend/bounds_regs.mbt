// CompCert v3.18, backend/Bounds.v, by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// RegSet is represented directly by its elements in IndexedMreg order.
// Inserting a register preserves strict order, so enumeration requires
// no further sorting or duplicate removal. As in Coq, Lsetstack records
// its source register even though the instruction does not define it.

///|
fn define_bounds_regs() -> Unit raise {
  let list_rec = @ind_types.thm("list_RECURSION")
  rec_def("bounds_insert_reg", list_rec, (
    #|(bounds_insert_reg : (Mreg, List[Mreg]) -> List[Mreg])(r, NIL) == [r] &&
    #|bounds_insert_reg(r, CONS(x, u)) ==
    #|  (if r == x { CONS(x, u) }
    #|   else if plt(indexedmreg_index(r), indexedmreg_index(x)) { CONS(r, CONS(x, u)) }
    #|   else { CONS(x, bounds_insert_reg(r, u)) })
  ))
  rec_def("bounds_regs_sorted", list_rec, (
    #|(bounds_regs_sorted : (List[Mreg]) -> Bool)(NIL) == T &&
    #|bounds_regs_sorted(CONS(x, u)) ==
    #|  ((∀ y : Mreg, MEM(y, u) → plt(indexedmreg_index(x), indexedmreg_index(y))) &&
    #|   bounds_regs_sorted(u))
  ))
  def("bounds_only_callee_saves", (
    #|∀ u : List[Mreg], bounds_only_callee_saves(u) == (∀ r : Mreg, MEM(r, u) → is_callee_save(r))
  ))
  def("bounds_record_reg", (
    #|∀ u : List[Mreg], ∀ r : Mreg, bounds_record_reg(u, r) ==
    #|  (if is_callee_save(r) { bounds_insert_reg(r, u) } else { u })
  ))
  def("bounds_record_regs", (
    #|∀ u : List[Mreg], ∀ rl : List[Mreg], bounds_record_regs(u, rl) == fold_left(bounds_record_reg, rl, u)
  ))
  def("bounds_record_regs_of_instr", (
    #|∀ u : List[Mreg], ∀ i : Linear_instruction, bounds_record_regs_of_instr(u, i) ==
    #|  (match i {
    #|    Linear_Lgetstack(sl, ofs, ty, r) => bounds_record_reg(u, r);
    #|    Linear_Lsetstack(r, sl, ofs, ty) => bounds_record_reg(u, r);
    #|    Linear_Lop(op, args, res) => bounds_record_reg(u, res);
    #|    Linear_Lload(chunk, addr, args, dst) => bounds_record_reg(u, dst);
    #|    Linear_Lbuiltin(ef, args, res) =>
    #|      bounds_record_regs(bounds_record_regs(u, params_of_builtin_res(res)), destroyed_by_builtin(ef));
    #|    other => u
    #|  })
  ))
  def("bounds_record_regs_of_function", (
    #|∀ f : Linear_function, bounds_record_regs_of_function(f) ==
    #|  fold_left(bounds_record_regs_of_instr, linear_fn_code(f), NIL)
  ))
  def("bounds_defined_by_instr", (
    #|∀ r' : Mreg, ∀ i : Linear_instruction, bounds_defined_by_instr(r', i) ==
    #|  (match i {
    #|    Linear_Lgetstack(sl, ofs, ty, r) => r' == r;
    #|    Linear_Lop(op, args, res) => r' == res;
    #|    Linear_Lload(chunk, addr, args, dst) => r' == dst;
    #|    Linear_Lbuiltin(ef, args, res) => MEM(r', params_of_builtin_res(res)) || MEM(r', destroyed_by_builtin(ef));
    #|    other => F
    #|  })
  ))
  rec_def("bounds_size_callee_save_area_rec", list_rec, (
    #|(bounds_size_callee_save_area_rec : (List[Mreg], Int) -> Int)(NIL, ofs) == ofs &&
    #|bounds_size_callee_save_area_rec(CONS(r, l), ofs) ==
    #|  bounds_size_callee_save_area_rec(l, align(ofs, typesize(mreg_type(r))) + typesize(mreg_type(r)))
  ))
}

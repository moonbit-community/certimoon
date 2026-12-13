// CompCert v3.18, backend/Bounds.v, the register scan and its invariants.
// See bounds_regs.mbt for the license.

///|
fn prove_bounds_fold_left() -> Unit raise {
  let args = "∀ f : (A, B) -> A, ∀ p : (A) -> Bool, "
  let step = "(∀ a : A, ∀ b : B, p(a) → p(f(a, b))) → "
  let list = "(∀ l : List[B], ∀ a : A, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let fold = thm("fold_left")
  lemma("bounds_fold_left_preserves", args + step + list + "p(a) → p(fold_left(f, l, a)))", seq([
    gens, @tactics.disch_tac, @lists.list_induct_tac, rw([fold]), op_meson([]),
  ]))
  lemma("bounds_fold_left_ensures", args + "∀ b0 : B, " + step + "(∀ a : A, p(f(a, b0))) → " +
    list + "MEM(b0, l) → p(fold_left(f, l, a)))", seq([
    gens, @tactics.disch_then(h => @tactics.assume_tac(@drule.match_mp(thm("bounds_fold_left_preserves"))(h))),
    @tactics.disch_tac, @lists.list_induct_tac, rw([fold, @lists.thm("MEM")]), op_meson([]),
  ]))
}

///|
fn prove_bounds_insert_reg() -> Unit raise {
  let r = "∀ r : Mreg, "
  let u = "∀ u : List[Mreg], "
  let mem = @lists.thm("MEM")
  let insert = thm("bounds_insert_reg")
  let sorted = thm("bounds_regs_sorted")
  let split = @tactics.repeat_tac(@class.cond_cases_tac)
  lemma("bounds_insert_reg_mem", "∀ y : Mreg, " + r + u + (
    #|MEM(y, bounds_insert_reg(r, u)) == (y == r || MEM(y, u))
  ), seq([
    @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac, rw([insert, mem]), split,
    rw([mem]), op_meson([]),
  ]))
  let compare = @simp.rewrite_rule(@list.List([thm("orderedloc_lt"), @ind_types.injectivity("loc")]))(
    kildall_spec_at(thm("orderedloc_compare"), ["R((x : Mreg))", "R((y : Mreg))"]))
  lemma("bounds_insert_reg_sorted", r + u + (
    #|bounds_regs_sorted(u) → bounds_regs_sorted(bounds_insert_reg(r, u))
  ), seq([
    @tactics.gen_tac, @lists.list_induct_tac, rw([insert, sorted, mem]), split,
    rw([sorted, mem, thm("bounds_insert_reg_mem")]), op_meson([@bool.gen_all(compare), thm("Plt_trans")]),
  ]))
  lemma("bounds_regs_sorted_norepet", u + "bounds_regs_sorted(u) → list_norepet(u)", seq([
    @lists.list_induct_tac, rw([sorted, thm("list_norepet_nil_iff"), thm("list_norepet_cons_iff")]),
    op_meson([thm("Plt_strict")]),
  ]))
}

///|
fn prove_bounds_size_callee_save_area_rec() -> Unit raise {
  let tm = @common.tm
  let pos = @bool.spec(tm("(ty : Typ)"), thm("typesize_pos"))
  let step = @tactics.prove(tm((
    #|∀ ofs : Int, ∀ ty : Typ, ofs <= align(ofs, typesize(ty)) + typesize(ty)
  )), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.mp_tac(pos),
    @tactics.mp_tac(@bool.spec(tm("(ofs : Int)"), @drule.match_mp(thm("align_le"))(pos))),
    @int.int_arith_tac,
  ]))
  lemma("bounds_size_callee_save_area_rec_incr", (
    #|∀ l : List[Mreg], ∀ ofs : Int, ofs <= bounds_size_callee_save_area_rec(l, ofs)
  ), seq([
    @lists.list_induct_tac, rw([thm("bounds_size_callee_save_area_rec"), @int.thm("INT_LE_REFL")]),
    op_meson([step, @int.int_arith(tm("∀ x : Int, ∀ y : Int, ∀ z : Int, x <= y → y <= z → x <= z"))]),
  ]))
}

///|
// Both the callee-save restriction and the ordering invariant hold
// initially and survive each of the two left folds.
fn prove_bounds_register_invariants() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let u = "∀ u : List[Mreg], "
  let r = "∀ r : Mreg, "
  let rl = "∀ rl : List[Mreg], "
  let i = "∀ i : Linear_instruction, "
  let f = "∀ f : Linear_function, "
  let record_reg = thm("bounds_record_reg")
  let record_regs = thm("bounds_record_regs")
  let instr = thm("bounds_record_regs_of_instr")
  let func = thm("bounds_record_regs_of_function")
  let preserve = thm("bounds_fold_left_preserves")
  lemma("bounds_record_reg_mem", u + r + (
    #|∀ x : Mreg, MEM(x, bounds_record_reg(u, r)) == (MEM(x, u) || x == r && is_callee_save(r))
  ), seq([
    gens, rw([record_reg]), @class.cond_cases_tac, rw([thm("bounds_insert_reg_mem")]), op_meson([]),
  ]))
  lemma("bounds_record_reg_only", u + r + (
    #|bounds_only_callee_saves(u) → bounds_only_callee_saves(bounds_record_reg(u, r))
  ), seq([rw([thm("bounds_only_callee_saves"), thm("bounds_record_reg_mem")]), op_meson([])]))
  lemma("bounds_record_reg_sorted", u + r + (
    #|bounds_regs_sorted(u) → bounds_regs_sorted(bounds_record_reg(u, r))
  ), seq([gens, rw([record_reg]), @class.cond_cases_tac, op_meson([thm("bounds_insert_reg_sorted")])]))
  for (label, p) in [("only", "bounds_only_callee_saves"), ("sorted", "bounds_regs_sorted")] {
    let step = thm("bounds_record_reg_" + label)
    let regs = @bool.mp(kildall_spec_at(preserve, ["bounds_record_reg", p]), step)
    lemma("bounds_record_regs_" + label, rl + u + "\{p}(u) → \{p}(bounds_record_regs(u, rl))",
      seq([rw([record_regs]), @tactics.accept_tac(regs)]))
    lemma("bounds_record_regs_of_instr_" + label, u + i + "\{p}(u) → \{p}(bounds_record_regs_of_instr(u, i))",
      seq([
        gens, cases_on("i", "Linear_instruction", "linear_instruction"), rw([instr]),
        op_meson([step, thm("bounds_record_regs_" + label)]),
      ]))
    let instructions = @bool.mp(kildall_spec_at(preserve, ["bounds_record_regs_of_instr", p]),
      thm("bounds_record_regs_of_instr_" + label))
    lemma("bounds_record_regs_of_function_" + label, f + "\{p}(bounds_record_regs_of_function(f))", seq([
      gens, rw([func]), @tactics.match_mp_tac(instructions), rw([thm(p), @lists.thm("MEM")]),
    ]))
  }
  lemma("bounds_record_regs_of_function_only_mem", f + r + (
    #|MEM(r, bounds_record_regs_of_function(f)) → is_callee_save(r)
  ), @tactics.accept_tac(@simp.rewrite_rule(@list.List([thm("bounds_only_callee_saves")]))(
    thm("bounds_record_regs_of_function_only"))))
  lemma("bounds_record_regs_of_function_norepet", f + "list_norepet(bounds_record_regs_of_function(f))",
    op_meson([thm("bounds_record_regs_of_function_sorted"), thm("bounds_regs_sorted_norepet")]))
}

///|
fn prove_bounds_record_regs_ok() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let u = "∀ u : List[Mreg], "
  let r = "∀ r : Mreg, "
  let rl = "∀ rl : List[Mreg], "
  let i = "∀ i : Linear_instruction, "
  let f = "∀ f : Linear_function, "
  let mem = thm("bounds_record_reg_mem")
  let regs = thm("bounds_record_regs")
  let instr = thm("bounds_record_regs_of_instr")
  let preserve = thm("bounds_fold_left_preserves")
  let ensure = thm("bounds_fold_left_ensures")
  let contains = "MEM((r : Mreg))"
  lemma("bounds_record_reg_incr", u + r + (
    #|∀ r' : Mreg, MEM(r', u) → MEM(r', bounds_record_reg(u, r))
  ), seq([rw([mem]), op_meson([])]))
  lemma("bounds_record_reg_ok", u + r + "is_callee_save(r) → MEM(r, bounds_record_reg(u, r))",
    seq([rw([mem]), op_meson([])]))
  let incr = thm("bounds_record_reg_incr")
  let ok = thm("bounds_record_reg_ok")
  lemma("bounds_record_regs_incr", r + rl + u + (
    #|MEM(r, u) → MEM(r, bounds_record_regs(u, rl))
  ), seq([
    gens, rw([regs]), op_meson([kildall_spec_at(preserve, ["bounds_record_reg", contains]), incr]),
  ]))
  lemma("bounds_record_regs_ok", r + rl + u + (
    #|MEM(r, rl) → is_callee_save(r) → MEM(r, bounds_record_regs(u, rl))
  ), seq([
    gens, rw([regs]), op_meson([kildall_spec_at(ensure, ["bounds_record_reg", contains, "(r : Mreg)"]), incr, ok]),
  ]))
  let regs_incr = thm("bounds_record_regs_incr")
  let cases = cases_on("i", "Linear_instruction", "linear_instruction")
  lemma("bounds_record_regs_of_instr_incr", r + u + i + (
    #|MEM(r, u) → MEM(r, bounds_record_regs_of_instr(u, i))
  ), seq([gens, cases, rw([instr]), op_meson([incr, regs_incr])]))
  lemma("bounds_record_regs_of_instr_ok", r + u + i + (
    #|bounds_defined_by_instr(r, i) → is_callee_save(r) → MEM(r, bounds_record_regs_of_instr(u, i))
  ), seq([
    gens, cases, rw([instr, thm("bounds_defined_by_instr")]), op_meson([ok, regs_incr, thm("bounds_record_regs_ok")]),
  ]))
  lemma("bounds_record_regs_of_function_ok", f + r + i + (
    #|MEM(i, linear_fn_code(f)) → bounds_defined_by_instr(r, i) → is_callee_save(r) →
    #|  MEM(r, bounds_record_regs_of_function(f))
  ), seq([
    gens, rw([thm("bounds_record_regs_of_function")]),
    op_meson([
      kildall_spec_at(ensure, ["bounds_record_regs_of_instr", contains, "(i : Linear_instruction)"]),
      thm("bounds_record_regs_of_instr_incr"), thm("bounds_record_regs_of_instr_ok"),
    ]),
  ]))
}

///|
fn prove_bounds_regs() -> Unit raise {
  prove_bounds_fold_left()
  prove_bounds_insert_reg()
  prove_bounds_register_invariants()
  prove_bounds_record_regs_ok()
  prove_bounds_size_callee_save_area_rec()
}

// CompCert v3.18, backend/Stackingproof.v, agreement with caller locations.
// See stacking_agree.mbt for the license.

///|
fn prove_stacking_agree_locs() -> Unit raise {
  let gen = @tactics.gen_tac
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let f = "∀ f : Linear_function, "
  let parent = f + "∀ ls0 : Linear_locset, "
  let current = "∀ ls : Linear_locset, "
  let args = f + current + "∀ ls0 : Linear_locset, "
  let agree = "stacking_agree_locs(f, ls, ls0) → "
  let within = "bounds_mreg_within_bounds(bounds_function_bounds(f), r)"
  let locs = thm("stacking_agree_locs")
  let bounds = thm("bounds_mreg_within_bounds")
  let assignment = [locs, thm("locmap_set"), thm("loc_diff"),
    @ind_types.injectivity("loc"), @ind_types.distinctness("loc")]
  lemma("stacking_agree_locs_set_reg", args + "∀ r : Mreg, ∀ v : Val, " + agree + (
    $|\{within} → stacking_agree_locs(f, locmap_set(R(r), v, ls), ls0)
  ), seq([rw(assignment), strip, @tactics.repeat_tac(@class.cond_cases_tac), op_meson([])]))
  lemma("stacking_caller_save_reg_within_bounds", f +
    "∀ r : Mreg, !is_callee_save(r) → \{within}", seq([rw([bounds]), op_meson([])]))
  let setreg = thm("stacking_agree_locs_set_reg")
  let caller = thm("stacking_caller_save_reg_within_bounds")
  lemma("stacking_agree_locs_set_pair", parent + "∀ p : Rpair[Mreg], ∀ v : Val, " + current + agree + (
    #|forall_rpair((r : Mreg) => !is_callee_save(r), p) →
    #|  stacking_agree_locs(f, locmap_setpair(p, v, ls), ls0)
  ), seq([
    gen, gen, gen, cases_on("p", "Rpair[Mreg]", "rpair"),
    rw([thm("locmap_setpair"), thm("forall_rpair")]), op_meson([setreg, caller]),
  ]))
  lemma("stacking_agree_locs_set_res", parent + "∀ res : Builtin_res[Mreg], ∀ v : Val, " + current + agree + (
    $|(∀ r : Mreg, MEM(r, params_of_builtin_res(res)) → \{within}) →
    #|  stacking_agree_locs(f, locmap_setres(res, v, ls), ls0)
  ), seq([
    gen, gen, @tactics.match_mp_tac(thm("builtin_res_induct")),
    rw([thm("locmap_setres"), thm("params_of_builtin_res"), @lists.thm("MEM"), @lists.thm("MEM_APPEND")]),
    strip, op_meson([setreg]),
  ]))
  let regs = parent + "∀ regs : List[Mreg], " + current + agree
  let after = " → stacking_agree_locs(f, ltl_undef_regs(regs, ls), ls0)"
  lemma("stacking_agree_locs_undef_regs", regs + "(∀ r : Mreg, MEM(r, regs) → \{within})" + after, seq([
    gen, gen, @lists.list_induct_tac, rw([thm("ltl_undef_regs"), @lists.thm("MEM")]),
    op_meson([setreg]),
  ]))
  lemma("stacking_agree_locs_undef_locs_1", regs + "(∀ r : Mreg, MEM(r, regs) → !is_callee_save(r))" + after,
    op_meson([thm("stacking_agree_locs_undef_regs"), caller]))
  lemma("stacking_agree_locs_undef_locs", regs + "!EX(is_callee_save, regs)" + after, seq([
    rw([@equal.gsym(@lists.thm("EX_MEM"))]), op_meson([thm("stacking_agree_locs_undef_locs_1")]),
  ]))
  lemma("stacking_agree_locs_set_slot", args + "∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ, ∀ v : Val, " + agree + (
    #|lineartyping_slot_writable(sl) → stacking_agree_locs(f, locmap_set(S(sl, ofs, ty), v, ls), ls0)
  ), seq([
    rw(assignment + [thm("lineartyping_slot_writable")]), strip,
    @tactics.repeat_tac(@class.cond_cases_tac), op_meson([]),
  ]))
  let saved = @tactics.prove(@common.tm((
    #|(∀ r : Mreg, callee_save_loc(R(r)) == is_callee_save(r)) &&
    #|(∀ ofs : Int, ∀ ty : Typ, callee_save_loc(S(Incoming, ofs, ty)))
  )), rw([thm("callee_save_loc"), @ind_types.distinctness("slot")]))
  lemma("stacking_agree_locs_return", args + "∀ ls' : Linear_locset, " + agree + (
    #|agree_callee_save(ls', ls) → stacking_agree_locs(f, ls', ls0)
  ), seq([rw([locs, bounds, thm("agree_callee_save")]), op_meson([saved])]))
}

///|
fn prove_stacking_agree() -> Unit raise {
  prove_stacking_agree_regs()
  prove_stacking_agree_locs()
}

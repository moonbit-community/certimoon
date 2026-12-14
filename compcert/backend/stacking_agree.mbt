// CompCert v3.18, backend/Stackingproof.v, by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.

///|
fn define_stacking_agree() -> Unit raise {
  def("stacking_agree_regs", (
    $|∀ j : \{op_injection_type}, ∀ ls : Linear_locset, ∀ rs : Mach_regset,
    #|stacking_agree_regs(j, ls, rs) == (∀ r : Mreg, val_inject(j, ls(R(r)), rs(r)))
  ))
  let args = "∀ f : Linear_function, ∀ ls : Linear_locset, ∀ ls0 : Linear_locset, "
  let unused = (
    #|(∀ r : Mreg, !bounds_mreg_within_bounds(bounds_function_bounds(f), r) → ls(R(r)) == ls0(R(r)))
  )
  let incoming = (
    #|(∀ ofs : Int, ∀ ty : Typ,
    #|  MEM(S(Incoming, ofs, ty), regs_of_rpairs(loc_parameters(linear_fn_sig(f)))) →
    #|  ls(S(Incoming, ofs, ty)) == ls0(S(Outgoing, ofs, ty)))
  )
  let agree = "stacking_agree_locs(f, ls, ls0)"
  def("stacking_agree_locs", args + "\{agree} == (\{unused} && \{incoming})")
  let fields = seq([rw([thm("stacking_agree_locs")]), op_meson([])])
  lemma("stacking_mk_agree_locs", args + "\{unused} → \{incoming} → \{agree}", fields)
  lemma("stacking_agree_unused_reg", args + "\{agree} → \{unused}", fields)
  lemma("stacking_agree_incoming", args + "\{agree} → \{incoming}", fields)
}

///|
fn prove_stacking_agree_regs() -> Unit raise {
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let j = "∀ j : \{op_injection_type}, "
  let sets = "∀ ls : Linear_locset, ∀ rs : Mach_regset, "
  let args = j + sets
  let agree = "stacking_agree_regs(j, ls, rs) → "
  let regs = thm("stacking_agree_regs")
  let undef = thm("val_inject_undef_l")
  lemma("stacking_agree_reg", args + "∀ r : Mreg, " + agree + "val_inject(j, ls(R(r)), rs(r))",
    seq([rw([regs]), op_meson([])]))
  lemma("stacking_agree_reglist", args + "∀ rl : List[Mreg], " + agree + (
    #|val_inject_list(j, ltl_reglist(ls, rl), MAP(rs, rl))
  ), seq([
    gen, gen, gen, rw([thm("ltl_reglist")]), @lists.list_induct_tac,
    rw([@lists.thm("MAP"), @bool.conjunct1(thm("val_inject_list_rules")),
      thm("val_inject_list_cons")]), op_meson([thm("stacking_agree_reg")]),
  ]))
  let values = "∀ v : Val, ∀ v' : Val, "
  let before = agree + "val_inject(j, v, v') → "
  lemma("stacking_agree_regs_set_reg", args + "∀ r : Mreg, " + values + before + (
    #|stacking_agree_regs(j, locmap_set(R(r), v, ls), emap_set(r, v', rs))
  ), seq([
    rw([regs, thm("locmap_set"), thm("loc_diff"), @ind_types.injectivity("loc"), thm("emap_set")]),
    strip, @tactics.repeat_tac(@class.cond_cases_tac), op_meson([]),
  ]))
  let setreg = thm("stacking_agree_regs_set_reg")
  let halves = [setreg, thm("hiword_inject"), thm("loword_inject")]
  lemma("stacking_agree_regs_set_pair", j + "∀ p : Rpair[Mreg], " + values + sets + before + (
    #|stacking_agree_regs(j, locmap_setpair(p, v, ls), mach_set_pair(p, v', rs))
  ), seq([
    gen, gen, cases_on("p", "Rpair[Mreg]", "rpair"),
    rw([thm("locmap_setpair"), thm("mach_set_pair")]), op_meson(halves),
  ]))
  lemma("stacking_agree_regs_set_res", j + "∀ res : Builtin_res[Mreg], " + values + sets + before + (
    #|stacking_agree_regs(j, locmap_setres(res, v, ls), mach_set_res(res, v', rs))
  ), seq([
    gen, @tactics.match_mp_tac(thm("builtin_res_induct")), strip,
    rw([thm("locmap_setres"), thm("mach_set_res")]), op_meson(halves),
  ]))
  lemma("stacking_agree_regs_exten", args + "∀ ls' : Linear_locset, ∀ rs' : Mach_regset, " + agree + (
    #|(∀ r : Mreg, ls'(R(r)) == Vundef || ls'(R(r)) == ls(R(r)) && rs'(r) == rs(r)) →
    #|stacking_agree_regs(j, ls', rs')
  ), seq([rw([regs]), op_meson([undef])]))
  lemma("stacking_agree_regs_undef_regs", j + "∀ rl : List[Mreg], " + sets + agree + (
    #|stacking_agree_regs(j, ltl_undef_regs(rl, ls), mach_undef_regs(rl, rs))
  ), seq([
    gen, @lists.list_induct_tac, rw([thm("ltl_undef_regs"), thm("mach_undef_regs")]),
    op_meson([setreg, undef]),
  ]))
  lemma("stacking_agree_regs_undef_caller_save_regs", args + agree + (
    #|stacking_agree_regs(j, ltl_undef_caller_save_regs(ls), mach_undef_caller_save_regs(rs))
  ), seq([
    gens, rw([regs, thm("ltl_undef_caller_save_regs"), thm("mach_undef_caller_save_regs")]),
    strip, @class.cond_cases_tac, op_meson([undef]),
  ]))
  lemma("stacking_agree_regs_set_slot", args + "∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ, ∀ v : Val, " + agree + (
    #|stacking_agree_regs(j, locmap_set(S(sl, ofs, ty), v, ls), rs)
  ), rw([regs, thm("locmap_set"), thm("loc_diff"), @ind_types.distinctness("loc")]))
  lemma("stacking_agree_regs_inject_incr", args + "∀ j' : \{op_injection_type}, " + agree + (
    #|inject_incr(j, j') → stacking_agree_regs(j', ls, rs)
  ), seq([rw([regs]), op_meson([thm("val_inject_incr")])]))
  lemma("stacking_agree_regs_call_regs", args + agree + "stacking_agree_regs(j, ltl_call_regs(ls), rs)",
    rw([regs, thm("ltl_call_regs")]))
}

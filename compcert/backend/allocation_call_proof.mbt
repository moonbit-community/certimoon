// CompCert v3.18, riscV/Conventions1.v and backend/Conventions.v,
// by Xavier Leroy (INRIA) and Prashanth Mundkur (SRI International).
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE. See allocation_call.mbt for the users.
//
// On RV64, typealign equals the stack slot size, and int_arg and
// float_arg cover all argument types. We prove ALL over the list
// before deriving the membership form of loc_arguments_rec_charact.

///|
fn prove_allocation_results() -> Unit raise {
  let by_result = seq([
    @tactics.gen_tac, kildall_split("proj_sig_res((sg : Signature))", "typ"),
    kildall_asm_rw([thm("loc_result"), thm("archi_ptr64")]),
  ])
  lemma("loc_result_type", (
    #|∀ sg : Signature, subtype(proj_sig_res(sg), typ_rpair(mreg_type, loc_result(sg)))
  ), seq([by_result, rw([thm("typ_rpair"), thm("mreg_type"), thm("archi_ptr64"), thm("subtype")])]))
  lemma("loc_result_caller_save", (
    #|∀ sg : Signature, forall_rpair((r : Mreg) => !is_callee_save(r), loc_result(sg))
  ), seq([by_result, rw([thm("forall_rpair"), thm("is_callee_save")])]))
  lemma("loc_result_pair", (
    #|∀ sg : Signature, match loc_result(sg) {
    #|  One(r) => T;
    #|  Twolong(r1, r2) => !(r1 == r2) && proj_sig_res(sg) == Tlong &&
    #|    subtype(Tint, mreg_type(r1)) && subtype(Tint, mreg_type(r2)) && !archi_ptr64
    #|}
  ), by_result)
  lemma("loc_result_exten", (
    #|∀ s1 : Signature, ∀ s2 : Signature, sig_res(s1) == sig_res(s2) → loc_result(s1) == loc_result(s2)
  ), seq([@tactics.repeat_tac(@tactics.strip_tac), kildall_asm_rw([thm("loc_result"), thm("proj_sig_res")])]))
}

///|
fn prove_allocation_arguments() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ok = "ALL(forall_rpair(loc_argument_acceptable), "
  let all = @lists.thm("ALL")
  let mem = @equal.gsym(@lists.thm("ALL_MEM"))
  let acceptable = thm("loc_argument_acceptable")
  let size = @tactics.prove(tm("∀ ty : Typ, typealign(ty) == locations_typesize(ty)"),
    seq([gens, cases_on("ty", "Typ", "typ"),
      rw([thm("typealign"), thm("locations_typesize"), thm("archi_align_int64"), thm("archi_align_float64")]),
      @tactics.conv_tac(@int.int_reduce_conv)]))
  let aligned = @tactics.prove(tm((
    #|∀ ofs : Int, ∀ ty : Typ, ofs >= int_of_num(0) →
    #| loc_argument_acceptable(S(Outgoing, align(ofs, locations_typesize(ty)), ty)) &&
    #| align(ofs, locations_typesize(ty)) + int_of_num(2) >= int_of_num(0)
  )), seq([
    gens, rw([acceptable, size]),
    @tactics.mp_tac(@bool.mp(kildall_spec_at(thm("align_le"), ["(ofs : Int)", "locations_typesize(ty)"]),
      @bool.spec(tm("(ty : Typ)"), thm("locations_typesize_pos")))),
    rw([@drule.match_mp(thm("align_divides"))(@bool.spec(tm("(ty : Typ)"), thm("locations_typesize_pos")))]),
    @int.int_arith_tac,
  ]))
  let nth = @tactics.prove(tm((
    #|∀ regs : List[Mreg], ALL((r : Mreg) => !is_callee_save(r), regs) →
    #| (∀ i : Int, ∀ r : Mreg, list_nth_z(regs, i) == SOME(r) → loc_argument_acceptable(R(r)))
  )), seq([rw([mem, acceptable]), op_meson([thm("list_nth_z_in")])]))
  let param_regs = (name : String) => {
    let caller_save = @tactics.prove(tm("ALL((r : Mreg) => !is_callee_save(r), \{name})"),
      rw([thm(name), all, thm("is_callee_save")]))
    @drule.match_mp(nth)(caller_save)
  }
  let ints = param_regs("int_param_regs")
  let floats = param_regs("float_param_regs")
  let extra = param_regs("float_extra_param_regs")
  let init = "∀ ri : Int, ∀ rf : Int, ∀ ofs : Int, "
  let pre = (
    $|∀ rec : (Int, Int, Int) -> List[Rpair[Loc]],
    $| (\{init} ofs >= int_of_num(0) → \{ok}rec(ri, rf, ofs))) →
    $| (\{init} ∀ ty : Typ, ofs >= int_of_num(0) →
  )
  let arg = [thm("archi_ptr64"), @pair.thm("LET_DEF"), all, thm("forall_rpair")]
  let find = (regs : String, index : String) => kildall_split("list_nth_z(\{regs}, (\{index} : Int))", "option")
  let int_ok = @tactics.prove(tm(pre + "\{ok}int_arg(ri, rf, ofs, ty, rec)))"),
    seq([@tactics.gen_tac, @tactics.disch_tac, gens, @tactics.disch_tac,
      find("int_param_regs", "ri"), kildall_asm_rw([thm("int_arg")] + arg), op_meson([aligned, ints])]))
  let float_ok = @tactics.prove(tm("∀ va : Bool, " + pre + "\{ok}float_arg(va, ri, rf, ofs, ty, rec)))"),
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.disch_tac, gens, @tactics.disch_tac,
      @class.asm_cases_tac(tm("(va : Bool)")), find("float_param_regs", "rf"), find("float_extra_param_regs", "ri"),
      kildall_asm_rw([thm("float_arg"), thm("list_nth_z")] + arg),
      op_meson([aligned, floats, extra])]))
  let args = "loc_arguments_rec(tys, fixed, ri, rf, ofs)"
  let all_ok = @tactics.prove(tm((
    $|∀ tys : List[Typ], ∀ fixed : Int, \{init} ofs >= int_of_num(0) → \{ok}\{args})
  )), seq([@lists.list_induct_tac, gens, rw([thm("loc_arguments_rec"), all, @pair.thm("LET_DEF")]),
    cases_on("h", "Typ", "typ"), rw([thm("archi_ptr64")]),
    @tactics.first_assum(ih => {
      let rest = @bool.spec(tm("(fixed : Int) - int_of_num(1)"), ih)
      let cont = tm("loc_arguments_rec((t : List[Typ]), (fixed : Int) - int_of_num(1))")
      @tactics.first(@list.List([
        @tactics.match_accept_tac(@bool.mp(@bool.spec(cont, int_ok), rest)),
        @tactics.match_accept_tac(@bool.mp(@bool.spec(cont, @bool.spec(tm("(fixed : Int) <= int_of_num(0)"), float_ok)), rest)),
      ]))
    }),
  ]))
  lemma("loc_arguments_rec_charact", (
    $|∀ tys : List[Typ], ∀ fixed : Int, \{init} ∀ p : Rpair[Loc], ofs >= int_of_num(0) →
    $| MEM(p, \{args}) → forall_rpair(loc_argument_acceptable, p)
  ), op_meson([@simp.rewrite_rule(@list.List([mem]))(all_ok)]))
  lemma("loc_arguments_acceptable", (
    #|∀ s : Signature, ∀ p : Rpair[Loc], MEM(p, loc_arguments(s)) → forall_rpair(loc_argument_acceptable, p)
  ), seq([rw([thm("loc_arguments")]),
    op_meson([thm("loc_arguments_rec_charact"), @int.int_arith(tm("int_of_num(0) >= int_of_num(0)"))])]))
  lemma("loc_arguments_main", "loc_arguments(signature_main) == NIL",
    rw([thm("loc_arguments"), thm("signature_main"), thm("proj_sig_args"), thm("sig_args"),
      @lists.thm("MAP"), thm("loc_arguments_rec")]))
  let component = @tactics.prove(tm((
    #|∀ p : Rpair[Loc], ∀ l : Loc, forall_rpair(loc_argument_acceptable, p) →
    #| MEM(l, regs_of_rpair(p)) → loc_argument_acceptable(l)
  )), seq([gens, cases_on("p", "Rpair[Loc]", "rpair"),
    rw([thm("forall_rpair"), thm("regs_of_rpair"), @lists.thm("MEM")]), op_meson([])]))
  lemma("loc_arguments_acceptable_2", (
    #|∀ s : Signature, ∀ l : Loc, MEM(l, regs_of_rpairs(loc_arguments(s))) → loc_argument_acceptable(l)
  ), op_meson([component, thm("in_regs_of_rpairs_inv"), thm("loc_arguments_acceptable")]))
}

///|
fn prove_allocation_call_values() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mem = @equal.gsym(@lists.thm("ALL_MEM"))
  let caller = @tactics.prove(tm((
    #|∀ ls : Ltl_locset, ∀ l : Loc, loc_argument_acceptable(l) →
    #| ltl_call_regs(ls)(parameter_of_argument(l)) == ls(l)
  )), seq([
    gens, @tactics.thenl(cases_on("l", "Loc", "loc"), @list.List([
      @tactics.all_tac, cases_on("a0", "Slot", "slot"),
    ])), rw([thm("loc_argument_acceptable"), thm("ltl_call_regs"), thm("parameter_of_argument")]),
  ]))
  let pair = @tactics.prove(tm((
    #|∀ ls : Ltl_locset, ∀ p : Rpair[Loc], forall_rpair(loc_argument_acceptable, p) →
    #| locmap_getpair(map_rpair(parameter_of_argument, p), ltl_call_regs(ls)) == locmap_getpair(p, ls)
  )), seq([
    gens, cases_on("p", "Rpair[Loc]", "rpair"),
    rw([thm("forall_rpair"), thm("map_rpair"), thm("locmap_getpair")]),
    @tactics.strip_tac, @simp.asm_simp_tac(@list.List([caller])),
  ]))
  let compose = @tactics.prove(tm((
    #|∀ f : (Rpair[Loc]) -> Val, ∀ args : List[Rpair[Loc]],
    #| MAP(f, MAP(map_rpair(parameter_of_argument), args)) ==
    #| MAP((p : Rpair[Loc]) => f(map_rpair(parameter_of_argument, p)), args)
  )), seq([@tactics.gen_tac, @lists.list_induct_tac, kildall_asm_rw([@lists.thm("MAP")])]))
  lemma("allocation_call_regs_param_values", (
    #|∀ sg : Signature, ∀ ls : Ltl_locset,
    #| MAP((p : Rpair[Loc]) => locmap_getpair(p, ltl_call_regs(ls)), loc_parameters(sg)) ==
    #| MAP((p : Rpair[Loc]) => locmap_getpair(p, ls), loc_arguments(sg))
  ), seq([
    gens, rw([thm("loc_parameters"), compose]), @tactics.match_mp_tac(@lists.thm("MAP_EQ")),
    rw([mem]), op_meson([thm("loc_arguments_acceptable"), pair]),
  ]))
  let returned = @tactics.prove(tm((
    #|∀ ls1 : Ltl_locset, ∀ ls2 : Ltl_locset, ∀ l : Loc,
    #| (match l { R(r) => T; S(sl, ofs, ty) => F }) → loc_argument_acceptable(l) →
    #| ltl_return_regs(ls1, ls2)(l) == ls2(l)
  )), seq([
    gens, cases_on("l", "Loc", "loc"), rw([thm("loc_argument_acceptable"), thm("ltl_return_regs")]),
    @tactics.disch_tac, kildall_asm_rw([]),
  ]))
  lemma("allocation_return_regs_arg_values", (
    #|∀ sg : Signature, ∀ ls1 : Ltl_locset, ∀ ls2 : Ltl_locset,
    #| tailcall_is_possible(sg) →
    #| MAP((p : Rpair[Loc]) => locmap_getpair(p, ltl_return_regs(ls1, ls2)), loc_arguments(sg)) ==
    #| MAP((p : Rpair[Loc]) => locmap_getpair(p, ls2), loc_arguments(sg))
  ), seq([
    gens, rw([thm("tailcall_is_possible_correct"), thm("tailcall_possible")]), @tactics.disch_tac,
    @tactics.match_mp_tac(@lists.thm("MAP_EQ")), rw([mem]), gens, @tactics.disch_tac,
    @tactics.match_mp_tac(thm("locmap_getpair_exten")), gens, @tactics.disch_tac,
    op_meson([returned, thm("in_regs_of_rpairs"), thm("loc_arguments_acceptable_2")]),
  ]))
}

///|
// A caller-save result may have been removed from the equations.
// Preserve all other equations before restoring its one or two parts.
fn prove_allocation_function_return() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let maps = "∀ rs : \{rtlgen_rs}, ∀ ls_before : Ltl_locset, ∀ ls_after : Ltl_locset, "
  let sat = thm("allocation_satisf")
  let saved = @tactics.prove(tm(maps + (
    #|∀ e : Allocation_eqs, allocation_satisf(rs, ls_before, e) → allocation_no_caller_saves(e) →
    #| agree_callee_save(ls_before, ls_after) → allocation_satisf(rs, ls_after, e)
  )), seq([
    rw([sat, thm("agree_callee_save"), thm("allocation_no_caller_saves"), @equal.gsym(@lists.thm("ALL_MEM"))]),
    strip, op_meson([]),
  ]))
  let restore = @tactics.prove(tm((
    $|∀ q : Allocation_equation, ∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, ∀ e : Allocation_eqs,
    #| allocation_satisf(rs, ls, allocation_remove_equation(q, e)) &&
    #| val_lessdef(allocation_sel_val(allocation_ekind(q), pmap_get(allocation_ereg(q), rs)), ls(allocation_eloc(q))) →
    #| allocation_satisf(rs, ls, e)
  )), seq([
    gens, rw([sat, thm("allocation_remove_iff")]), @tactics.strip_tac,
    @tactics.x_gen_tac(tm("(x : Allocation_equation)")), @tactics.disch_tac,
    @class.asm_cases_tac(tm("(x : Allocation_equation) == (q : Allocation_equation)")),
    kildall_asm_rw([]), op_meson([]),
  ]))
  let parts = @tactics.prove(tm((
    #|∀ v : Val, ∀ hi : Val, ∀ lo : Val, val_lessdef(v, val_longofwords(hi, lo)) →
    #| val_lessdef(val_hiword(v), hi) && val_lessdef(val_loword(v), lo)
  )), seq([gens, @tactics.disch_then(h => {
    let part = (word : String) => cminorgen_apply("lessdef_trans", [
      @drule.match_mp(thm(word + "_lessdef"))(h),
      kildall_spec_at(thm("allocation_val_" + word + "_longofwords"), ["(hi : Val)", "(lo : Val)"]),
    ])
    @tactics.accept_tac(@bool.conj(part("hiword"), part("loword")))
  })]))
  let result = @simp.asm_simp_tac(@list.List([
    thm("allocation_ekind"), thm("allocation_ereg"), thm("allocation_eloc"),
    thm("allocation_sel_val"), thm("pmap_gss"),
  ]))
  let put = (q : String, rest : @tactics.Tactic) => seq([
    @tactics.match_mp_tac(@bool.spec(tm(q), restore)),
    @tactics.thenl(@tactics.conj_tac, @list.List([rest, result])),
  ])
  let keep = op_meson([saved, thm("allocation_reg_unconstrained_satisf")])
  let setup = seq([
    rw([thm("allocation_remove_equations_res"), thm("regs_of_rpair"), @lists.thm("MAP"),
      @lists.thm("ALL"), thm("allocation_reg_loc_unconstrained"), thm("map_rpair"), thm("locmap_getpair")]),
    @tactics.try_tac(@class.cond_cases_tac),
    rw([@ind_types.injectivity("option"), @ind_types.distinctness("option")]),
    @tactics.disch_tac, subst_vars(), strip,
  ])
  lemma("allocation_function_return_satisf", maps + (
    #|∀ res : Positive, ∀ res' : Rpair[Mreg], ∀ sg : Signature, ∀ e : Allocation_eqs, ∀ e' : Allocation_eqs, ∀ v : Val,
    #| res' == loc_result(sg) → allocation_remove_equations_res(res, res', e) == SOME(e') →
    #| allocation_satisf(rs, ls_before, e') →
    #| ALL((l : Loc) => allocation_reg_loc_unconstrained(res, l, e'), MAP(R, regs_of_rpair(res'))) →
    #| allocation_no_caller_saves(e') → val_lessdef(v, locmap_getpair(map_rpair(R, res'), ls_after)) →
    #| agree_callee_save(ls_before, ls_after) → allocation_satisf(pmap_set(res, v, rs), ls_after, e)
  ), seq([
    gens, @tactics.disch_then(_ => @tactics.all_tac),
    @tactics.thenl(cases_on("res'", "Rpair[Mreg]", "rpair"), @list.List([
      seq([setup, put("Alloc_Eq(Alloc_Full, res, R(a))", keep)]),
      seq([setup,
        @tactics.first_assum(h => @tactics.strip_assume_tac(@drule.match_mp(parts)(h))),
        put("Alloc_Eq(Alloc_High, res, R(a0))", put("Alloc_Eq(Alloc_Low, res, R(a1))", keep))]),
    ])),
  ]))
}

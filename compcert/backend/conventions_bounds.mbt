// CompCert v3.18, backend/Conventions.v, argument area bounds.
// See conventions.mbt for the license. The upper bound counts slots,
// so an argument on the stack contributes its offset plus its size.

///|
fn prove_conventions_bounds() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let loc = @tactics.thenl(cases_on("l", "Loc", "loc"), @list.List([
    @tactics.all_tac, cases_on("a0", "Slot", "slot"),
  ]))
  let max1 = thm("max_outgoing_1")
  let max2 = thm("max_outgoing_2")
  let fold = thm("fold_left")
  let step = @tactics.prove(tm("∀ n : Int, ∀ l : Loc, n <= max_outgoing_1(n, l)"),
    seq([gens, loc, rw([max1]), @int.int_arith_tac]))
  let trans = @int.int_arith(tm("∀ a : Int, ∀ b : Int, ∀ c : Int, a <= b → b <= c → a <= c"))
  let pair = @tactics.prove(tm("∀ n : Int, ∀ p : Rpair[Loc], n <= max_outgoing_2(n, p)"),
    seq([gens, cases_on("p", "Rpair[Loc]", "rpair"), rw([max2]), op_meson([step, trans])]))
  let above = @tactics.prove(tm((
    #|∀ args : List[Rpair[Loc]], ∀ n : Int, n <= fold_left(max_outgoing_2, args, n)
  )), seq([@lists.list_induct_tac, rw([fold]), op_meson([pair, trans, @int.int_arith(tm("∀ n : Int, n <= n"))])]))
  let ge = @int.int_arith(tm("∀ x : Int, ∀ y : Int, x <= y → y >= x"))
  lemma("fold_max_outgoing_above", (
    #|∀ args : List[Rpair[Loc]], ∀ n : Int, fold_left(max_outgoing_2, args, n) >= n
  ), op_meson([ge, above]))
  lemma("size_arguments_above", "∀ sg : Signature, size_arguments(sg) >= int_of_num(0)",
    rw([thm("size_arguments"), thm("fold_max_outgoing_above")]))
  let slot = "S(Outgoing, ofs, ty)"
  let size = "ofs + locations_typesize(ty)"
  let params = "∀ ofs : Int, ∀ ty : Typ, "
  let own = @tactics.prove(tm(params + "∀ n : Int, \{size} <= max_outgoing_1(n, \{slot})"),
    seq([rw([max1]), @int.int_arith_tac]))
  let pair_bound = @tactics.prove(tm(params + (
    $|∀ p : Rpair[Loc], ∀ n : Int, MEM(\{slot}, regs_of_rpair(p)) → \{size} <= max_outgoing_2(n, p)
  )), seq([
    gens, cases_on("p", "Rpair[Loc]", "rpair"), rw([max2, thm("regs_of_rpair"), @lists.thm("MEM")]),
    @tactics.strip_tac, subst_vars(), op_meson([own, step, trans]),
  ]))
  let bound = @tactics.prove(tm(params + (
    #|∀ args : List[Rpair[Loc]], ∀ n : Int,
    $|MEM(\{slot}, regs_of_rpairs(args)) → \{size} <= fold_left(max_outgoing_2, args, n)
  )), seq([
    @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac,
    rw([fold, thm("regs_of_rpairs"), @lists.thm("MEM"), @lists.thm("MEM_APPEND")]),
    op_meson([pair_bound, trans, above]),
  ]))
  lemma("loc_arguments_bounded", "∀ sg : Signature, " + params +
    "MEM(\{slot}, regs_of_rpairs(loc_arguments(sg))) → \{size} <= size_arguments(sg)",
    seq([rw([thm("size_arguments")]), op_meson([bound])]))
  let positive = @tactics.prove(tm("∀ sg : Signature, " + params + (
    $| MEM(\{slot}, regs_of_rpairs(loc_arguments(sg))) → size_arguments(sg) > int_of_num(0)
  )), seq([
    gens, @tactics.disch_then(h => seq([
      @tactics.mp_tac(@drule.match_mp(thm("loc_arguments_bounded"))(h)),
      @tactics.mp_tac(@drule.match_mp(thm("loc_arguments_acceptable_2"))(h)),
      @tactics.mp_tac(@bool.spec(tm("(ty : Typ)"), thm("locations_typesize_pos"))),
      rw([thm("loc_argument_acceptable")]), @int.int_arith_tac,
    ])),
  ]))
  lemma("zero_size_arguments_tailcall_possible", (
    #|∀ sg : Signature, size_arguments(sg) == int_of_num(0) → tailcall_possible(sg)
  ), seq([
    rw([thm("tailcall_possible")]), @tactics.gen_tac, @tactics.disch_tac, @tactics.gen_tac, loc,
    rw([]), @tactics.disch_then(h => seq([
      @tactics.mp_tac(@drule.match_mp(thm("loc_arguments_acceptable_2"))(h)),
      rw([thm("loc_argument_acceptable")]),
      g => @tactics.mp_tac(@drule.match_mp(positive)(h))(g), kildall_asm_rw([]), @int.int_arith_tac,
    ])),
  ]))
  let mapped = @tactics.prove(tm((
    #|∀ args : List[Rpair[Loc]], regs_of_rpairs(MAP(map_rpair(parameter_of_argument), args)) ==
    #|  MAP(parameter_of_argument, regs_of_rpairs(args))
  )), seq([
    @lists.list_induct_tac, kildall_asm_rw([@lists.thm("MAP"), thm("regs_of_rpairs"), @lists.thm("MAP_APPEND")]),
    cases_on("h", "Rpair[Loc]", "rpair"), rw([thm("map_rpair"), thm("regs_of_rpair"), @lists.thm("MAP")]),
  ]))
  let incoming = @tactics.prove(tm(params + (
    #|∀ l : Loc, loc_argument_acceptable(l) → S(Incoming, ofs, ty) == parameter_of_argument(l) →
    #| l == S(Outgoing, ofs, ty)
  )), seq([
    gens, loc, rw([thm("loc_argument_acceptable"), thm("parameter_of_argument"),
      @ind_types.distinctness("loc"), @ind_types.injectivity("loc")]), op_meson([]),
  ]))
  lemma("incoming_slot_in_parameters", params + (
    #|∀ sg : Signature, MEM(S(Incoming, ofs, ty), regs_of_rpairs(loc_parameters(sg))) →
    $| MEM(\{slot}, regs_of_rpairs(loc_arguments(sg)))
  ), seq([
    rw([thm("loc_parameters"), mapped, @lists.thm("MEM_MAP")]),
    op_meson([thm("loc_arguments_acceptable_2"), incoming]),
  ]))
}

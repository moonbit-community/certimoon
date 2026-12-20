// CompCert v3.18, backend/Lineartyping.v, locations and builtin
// results. Copyright INRIA. Distributed under the INRIA Non-Commercial
// License Agreement. See LICENSE.

///|
fn define_lineartyping_locset() -> Unit raise {
  rec_def("lineartyping_wt_builtin_res", thm("builtin_res_recursion"), (
    #|(lineartyping_wt_builtin_res : (Typ, Builtin_res[Mreg]) -> Bool)(ty, BR(r)) ==
    #|  subtype(ty, mreg_type(r)) &&
    #|lineartyping_wt_builtin_res(ty, BR_none) == T &&
    #|lineartyping_wt_builtin_res(ty, BR_splitlong(hi, lo)) ==
    #|  (lineartyping_wt_builtin_res(Tint, hi) && lineartyping_wt_builtin_res(Tint, lo))
  ))
  def("lineartyping_wt_locset", (
    #|∀ ls : Linear_locset, lineartyping_wt_locset(ls) ==
    #|  (∀ l : Loc, val_has_type(ls(l), loc_type(l)))
  ))
}

///|
fn prove_lineartyping_locset() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let wt = thm("lineartyping_wt_locset")
  let undef = @tactics.prove(tm("∀ t : Typ, val_has_type(Vundef, t)"), rw([thm("val_has_type")]))
  // A stack write normalizes the value to the slot's chunk. An
  // overlapping location becomes undefined, which has every type.
  let chunk = @tactics.prove(tm("∀ ty : Typ, type_of_chunk(chunk_of_type(ty)) == ty"),
    seq([gens, cases_on("ty", "Typ", "typ"), rw([thm("chunk_of_type"), thm("type_of_chunk")])]))
  let load = @simp.rewrite_rule(@list.List([chunk]))(
    @bool.spec(tm("chunk_of_type((ty : Typ))"), thm("load_result_type")))
  let set = seq([
    rw([wt, thm("locmap_set")]), strip,
    @tactics.thenl(@class.cond_cases_tac, @list.List([
      seq([subst_vars(), kildall_asm_rw([thm("loc_type"), load])]),
      seq([@class.cond_cases_tac, kildall_asm_rw([undef])]),
    ])),
  ])
  let ls = "∀ ls : Linear_locset, "
  lemma("lineartyping_wt_setreg", ls + (
    #|∀ r : Mreg, ∀ v : Val, val_has_type(v, mreg_type(r)) → lineartyping_wt_locset(ls) →
    #|  lineartyping_wt_locset(locmap_set(R(r), v, ls))
  ), set)
  lemma("lineartyping_wt_setstack", ls + (
    #|∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ, ∀ v : Val, lineartyping_wt_locset(ls) →
    #|  lineartyping_wt_locset(locmap_set(S(sl, ofs, ty), v, ls))
  ), set)
  let setreg = thm("lineartyping_wt_setreg")
  lemma("lineartyping_wt_undef_regs", (
    #|∀ rs : List[Mreg], ∀ ls : Linear_locset, lineartyping_wt_locset(ls) →
    #|  lineartyping_wt_locset(ltl_undef_regs(rs, ls))
  ), seq([@lists.list_induct_tac, rw([thm("ltl_undef_regs")]), op_meson([setreg, undef])]))
  let typed = ls + "lineartyping_wt_locset(ls) → "
  let returned = "∀ caller : Linear_locset, ∀ callee : Linear_locset, " +
    "lineartyping_wt_locset(caller) → lineartyping_wt_locset(callee) → "
  for (name, params, args) in [
    ("call_regs", typed, "ls"),
    ("return_regs", returned, "caller, callee"),
    ("undef_caller_save_regs", typed, "ls"),
  ] {
    lemma("lineartyping_wt_" + name, params + "lineartyping_wt_locset(ltl_\{name}(\{args}))", seq([
      rw([wt, thm("ltl_" + name)]), strip,
      @tactics.thenl(cases_on("l", "Loc", "loc"), @list.List([
        @tactics.all_tac, cases_on("a0", "Slot", "slot"),
      ])),
      rw([undef]), @tactics.try_tac(@class.cond_cases_tac), kildall_asm_rw([undef]),
      op_meson([thm("loc_type")]),
    ]))
  }
  lemma("lineartyping_wt_init", "lineartyping_wt_locset(locmap_init(Vundef))",
    rw([wt, thm("locmap_init"), undef]))
  let halves = @tactics.prove(tm((
    #|∀ v : Val, val_has_type(val_hiword(v), Tint) && val_has_type(val_loword(v), Tint)
  )), seq([
    gens, cases_on("v", "Val", "val"), rw([thm("val_hiword"), thm("val_loword"), thm("val_has_type")]),
  ]))
  let pair = (name : String) => @tactics.mp_tac(@bool.spec(tm("(sg : Signature)"), thm(name)))
  lemma("lineartyping_wt_setpair", (
    #|∀ sg : Signature, ∀ v : Val, ∀ rs : Linear_locset,
    #|val_has_type(v, proj_sig_res(sg)) → lineartyping_wt_locset(rs) →
    #|  lineartyping_wt_locset(locmap_setpair(loc_result(sg), v, rs))
  ), seq([
    gens, pair("loc_result_type"), pair("loc_result_pair"),
    kildall_split("loc_result((sg : Signature))", "rpair"),
    kildall_asm_rw([thm("typ_rpair"), thm("locmap_setpair")]),
    op_meson([setreg, thm("has_subtype"), halves]),
  ]))
  lemma("lineartyping_wt_setres", (
    #|∀ res : Builtin_res[Mreg], ∀ ty : Typ, ∀ v : Val, ∀ rs : Linear_locset,
    #|lineartyping_wt_builtin_res(ty, res) → val_has_type(v, ty) → lineartyping_wt_locset(rs) →
    #|  lineartyping_wt_locset(locmap_setres(res, v, rs))
  ), seq([
    @tactics.match_mp_tac(thm("builtin_res_induct")),
    rw([thm("lineartyping_wt_builtin_res"), thm("locmap_setres")]),
    strip, op_meson([setreg, thm("has_subtype"), halves]),
  ]))
}

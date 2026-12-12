// CompCert's common/Events.v (v3.18), external calls under memory
// extension. The interval lemmas make explicit the source proofs that
// a successful write or free touches only bytes in bounds before it.

///|
fn extcall_extends_body(op : String) -> String {
  extcall_arguments + "∀ m1' : Mem, ∀ vargs' : List[Val], \{op}(ge, vargs, m1, t, vres, m2) → mem_extends(m1, m1') → val_lessdef_list(vargs, vargs') → (∃ vres' : Val, ∃ m2' : Mem, \{op}(ge, vargs', m1', t, vres', m2') && val_lessdef(vres, vres') && mem_extends(m2, m2') && mem_unchanged_on(loc_out_of_bounds(m1), m1', m2'))"
}

///|
fn prove_event_extends_operations() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ge = "∀ ge : Senv, "
  let d = @ind_types.distinctness("val")
  let none = lemma(
    "eventval_match_defined",
    ge + "∀ ev : Eventval, ∀ ty : Typ, ∀ v : Val, eventval_match(ge, ev, ty, v) → !(v == Vundef)",
    seq([gens, @tactics.disch_then(h => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("eventval_match_cases")]))(h))), subst_vars(), rw([d, @equal.gsym(d)])]),
  )
  let no_undef = lemma(
    "eventval_list_match_defined",
    ge + "∀ evl : List[Eventval], ∀ tyl : List[Typ], ∀ vl : List[Val], eventval_list_match(ge, evl, tyl, vl) → !MEM(Vundef, vl)",
    seq([@tactics.match_mp_tac(thm("eventval_list_match_induct")), rw([@lists.thm("MEM")]), meson([none])]),
  )
  let _ = lemma(
    "eventval_list_match_lessdef",
    ge + "∀ evl : List[Eventval], ∀ tyl : List[Typ], ∀ vl1 : List[Val], eventval_list_match(ge, evl, tyl, vl1) → (∀ vl2 : List[Val], val_lessdef_list(vl1, vl2) → eventval_list_match(ge, evl, tyl, vl2))",
    meson([no_undef, thm("lessdef_list_inv")]),
  )
  let _ = lemma(
    "val_lessdef_list_cons_l",
    "∀ h : Val, ∀ t : List[Val], ∀ ys : List[Val], val_lessdef_list(CONS(h, t), ys) == (∃ h' : Val, ∃ t' : List[Val], ys == CONS(h', t') && val_lessdef(h, h') && val_lessdef_list(t, t'))",
    seq([gens, @tactics.struct_cases_tac(@bool.ispec(tm("(ys : List[Val])"), @ind_types.cases("list"))),
      rw([thm("val_lessdef_list_nil"), thm("val_lessdef_list_cons"), @ind_types.injectivity("list"), @ind_types.distinctness("list"), @equal.gsym(@ind_types.distinctness("list"))]), meson([])]),
  )
  let load = lemma(
    "volatile_load_extends",
    ge + "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Word[64], ∀ t : List[Event], ∀ v : Val, ∀ m' : Mem, volatile_load(ge, chunk, m, b, ofs, t, v) → mem_extends(m, m') → (∃ v' : Val, volatile_load(ge, chunk, m', b, ofs, t, v') && val_lessdef(v, v'))",
    seq([
      gens, @tactics.disch_then(h => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("volatile_load_cases")]))(h))),
      subst_vars(), meson([thm("volatile_load_rules"), thm("lessdef_same"), thm("mem_loadv_extends")]),
    ]),
  )
  let put = (op : String, fact : String, access : Array[@kernel.Thm], args : String, range : String) =>
    lemma(op + "_in_bounds", args + " → " + range,
      seq([gens, @tactics.disch_then(h => seq([rw([thm("loc_out_of_bounds")]),
        meson([@simp.rewrite_rule(ths(access))(@drule.match_mp(thm(fact))(h)), thm("mem_perm_cur_max"), thm("mem_perm_implies"), thm("perm_order_rules")])] ))]))
  let int = "∀ i : Int, "
  let op = "∀ m : Mem, ∀ b : Positive, "
  let store = put("extcall_store", "mem_store_valid_access_3", [thm("mem_valid_access"), thm("mem_range_perm")],
    op + "∀ ofs : Int, ∀ chunk : Memory_chunk, ∀ v : Val, ∀ m2 : Mem, mem_store(chunk, m, b, ofs, v) == SOME(m2)",
    "(\{int}ofs <= i && i < ofs + size_chunk(chunk) → !loc_out_of_bounds(m, b, i))")
  let _ = put("extcall_storebytes", "mem_storebytes_range_perm", [thm("mem_range_perm")],
    op + "∀ ofs : Int, ∀ bytes : List[Memval], ∀ m2 : Mem, mem_storebytes(m, b, ofs, bytes) == SOME(m2)",
    "(\{int}ofs <= i && i < ofs + int_of_num(LENGTH(bytes)) → !loc_out_of_bounds(m, b, i))")
  let _ = put("extcall_free", "mem_free_range_perm", [thm("mem_range_perm")],
    op + "∀ lo : Int, ∀ hi : Int, ∀ m2 : Mem, mem_free(m, b, lo, hi) == SOME(m2)",
    "(\{int}lo <= i && i < hi → !loc_out_of_bounds(m, b, i))")
  let vst = lemma(
    "volatile_store_extends",
    ge + "∀ chunk : Memory_chunk, ∀ m1 : Mem, ∀ b : Positive, ∀ ofs : Word[64], ∀ v : Val, ∀ t : List[Event], ∀ m2 : Mem, ∀ m1' : Mem, ∀ v' : Val, volatile_store(ge, chunk, m1, b, ofs, v, t, m2) → mem_extends(m1, m1') → val_lessdef(v, v') → (∃ m2' : Mem, volatile_store(ge, chunk, m1', b, ofs, v', t, m2') && mem_extends(m2, m2') && mem_unchanged_on(loc_out_of_bounds(m1), m1', m2'))",
    seq([
      gens, @tactics.disch_then(h => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("volatile_store_cases")]))(h))),
      subst_vars(), strip(),
      @tactics.first(@list.List([
        meson([thm("volatile_store_rules"), thm("eventval_match_lessdef"), thm("load_result_lessdef"), thm("mem_unchanged_on_refl")]),
        seq([
          @tactics.first_assum(h => @tactics.assume_tac(@drule.match_mp(store)(@drule.match_mp(thm("mem_storev_store"))(h)))),
          have("∃ m3 : Mem, mem_storev(chunk, (m1' : Mem), Vptr(b, ofs), v') == SOME(m3) && mem_extends(m2, m3)", meson([thm("mem_storev_extends"), thm("lessdef_same")])),
          @tactics.first_x_assum(h => @tactics.choose_then(@tactics.strip_assume_tac)(h)),
          meson([thm("volatile_store_rules"), thm("mem_storev_unchanged_on")]),
        ]),
      ])),
    ]),
  )
  let inversion = [thm("val_lessdef_list_cons_l"), thm("val_lessdef_list_nil"), thm("val_lessdef_iff"), d, @equal.gsym(d)]
  for item in [("volatile_load_sem", load), ("volatile_store_sem", vst)] {
    let rule = thm(item.0 + "_rules")
    let _ = lemma(item.0 + "_extends", "∀ chunk : Memory_chunk, " + extcall_extends_body(item.0 + "(chunk)"),
      seq([
        gens, @tactics.disch_then(h => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm(item.0 + "_cases")]))(h))),
        subst_vars(), rw(inversion), strip(), subst_vars(),
        meson([item.1, rule, thm("mem_unchanged_on_refl"), thm("lessdef_same"), thm("val_lessdef_iff")]),
      ]))
  }
}

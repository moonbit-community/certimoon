// CompCert v3.18, backend/Locations.v, total ordering over locations.
// See locations.mbt for the license.
//
// OrderedIndexed instances compare positive indices. Their equality is
// HOL equality and the compare theorems state trichotomy. The slot type
// breaks ties between stack locations at the same word offset.

///|
fn define_locations_order() -> Unit raise {
  def("indexedtyp_index", (
    #|∀ ty : Typ, indexedtyp_index(ty) == (match ty {
    #|  Tany32 => XH; Tint => XO(XH); Tsingle => XI(XH);
    #|  Tany64 => XO(XO(XH)); Tfloat => XI(XO(XH)); Tlong => XO(XI(XH))
    #|})
  ))
  def("indexedslot_index", (
    #|∀ sl : Slot, indexedslot_index(sl) ==
    #|  (match sl { Local => XH; Incoming => XO(XH); Outgoing => XI(XH) })
  ))
  def("orderedtyp_lt", (
    #|∀ x : Typ, ∀ y : Typ, orderedtyp_lt(x, y) == plt(indexedtyp_index(x), indexedtyp_index(y))
  ))
  def("orderedslot_lt", (
    #|∀ x : Slot, ∀ y : Slot, orderedslot_lt(x, y) == plt(indexedslot_index(x), indexedslot_index(y))
  ))
  def("orderedloc_lt", (
    #|(orderedloc_lt : (Loc, Loc) -> Bool)(R(r1), R(r2)) ==
    #|  plt(indexedmreg_index(r1), indexedmreg_index(r2)) &&
    #|orderedloc_lt(R(r), S(sl, ofs, ty)) == T &&
    #|orderedloc_lt(S(sl, ofs, ty), R(r)) == F &&
    #|orderedloc_lt(S(sl1, ofs1, ty1), S(sl2, ofs2, ty2)) ==
    #|  (orderedslot_lt(sl1, sl2) || (sl1 == sl2 &&
    #|    (ofs1 < ofs2 || (ofs1 == ofs2 && orderedtyp_lt(ty1, ty2)))))
  ))
  def("orderedloc_diff_low_bound", (
    #|(orderedloc_diff_low_bound : (Loc) -> Loc)(R(r)) == R(r) &&
    #|orderedloc_diff_low_bound(S(sl, ofs, ty)) == S(sl, ofs - int_of_num(1), Tany64)
  ))
  def("orderedloc_diff_high_bound", (
    #|(orderedloc_diff_high_bound : (Loc) -> Loc)(R(r)) == R(r) &&
    #|orderedloc_diff_high_bound(S(sl, ofs, ty)) ==
    #|  S(sl, ofs + locations_typesize(ty) - int_of_num(1), Tlong)
  ))
}

///|
fn prove_locations_order() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let plt = thm("plt")
  let trans = thm("Plt_trans")
  let strict = thm("Plt_strict")
  let compare = @tactics.prove(@common.tm((
    #|∀ p : Positive, ∀ q : Positive, plt(p, q) || p == q || plt(q, p)
  )), seq([rw([plt]), op_meson([
    thm("pos_to_num_inj"), @int.arith_rule(@common.tm("∀ x : Num, ∀ y : Num, x < y || x == y || y < x")),
  ])]))
  for (ty, kind) in [("Typ", "typ"), ("Slot", "slot")] {
    let index = "indexed\{kind}_index"
    let name = "ordered\{kind}"
    let lt = name + "_lt"
    let ctx = "∀ x : \{ty}, ∀ y : \{ty}, "
    lemma(index + "_inj", ctx + "\{index}(x) == \{index}(y) → x == y", seq([
      gens, cases_on("x", ty, kind), cases_on("y", ty, kind),
      rw([thm(index), thm("positive_distinct"), thm("positive_inj")]),
    ]))
    lemma(lt + "_trans", ctx + "∀ z : \{ty}, \{lt}(x, y) → \{lt}(y, z) → \{lt}(x, z)",
      seq([rw([thm(lt)]), op_meson([trans])]))
    lemma(lt + "_not_eq", ctx + "\{lt}(x, y) → !(x == y)",
      seq([rw([thm(lt)]), op_meson([strict])]))
    lemma(name + "_compare", ctx + "\{lt}(x, y) || x == y || \{lt}(y, x)",
      seq([rw([thm(lt)]), op_meson([compare, thm(index + "_inj")])]))
  }
  let lt = thm("orderedloc_lt")
  let loc = (x : String) => cases_on(x, "Loc", "loc")
  let ctx = "∀ x : Loc, ∀ y : Loc, "
  lemma("orderedloc_lt_trans", ctx + (
    #|∀ z : Loc, orderedloc_lt(x, y) → orderedloc_lt(y, z) → orderedloc_lt(x, z)
  ), seq([
    gens, loc("x"), loc("y"), loc("z"), rw([lt]), strip, subst_vars(),
    op_meson([trans, thm("orderedslot_lt_trans"), @int.thm("INT_LT_TRANS"), thm("orderedtyp_lt_trans")]),
  ]))
  let irreflexive = @tactics.prove(@common.tm("∀ l : Loc, !orderedloc_lt(l, l)"), seq([
    gens, loc("l"), rw([lt, thm("orderedslot_lt"), thm("orderedtyp_lt"), strict, @int.thm("INT_LT_REFL")]),
  ]))
  lemma("orderedloc_lt_not_eq", ctx + "orderedloc_lt(x, y) → !(x == y)", op_meson([irreflexive]))
  let registers = @tactics.prove(@common.tm((
    #|∀ r1 : Mreg, ∀ r2 : Mreg, plt(indexedmreg_index(r1), indexedmreg_index(r2)) ||
    #|  r1 == r2 || plt(indexedmreg_index(r2), indexedmreg_index(r1))
  )), op_meson([compare, thm("indexedmreg_index_inj")]))
  let slots = thm("orderedslot_compare")
  lemma("orderedloc_compare", ctx + "orderedloc_lt(x, y) || x == y || orderedloc_lt(y, x)", seq([
    gens, loc("x"), loc("y"), rw([lt, @ind_types.injectivity("loc")]),
    op_meson([registers, slots, @int.thm("INT_LT_TOTAL"), thm("orderedtyp_compare")]),
  ]))

  // At the low endpoint only the one-word types fit below Tany64.
  // At the high endpoint no type follows Tlong.
  let endpoint = seq([
    @tactics.gen_tac, cases_on("ty", "Typ", "typ"),
    rw([thm("orderedtyp_lt"), thm("indexedtyp_index"), plt, thm("pos_to_num"), thm("locations_typesize")]),
    @tactics.conv_tac(@calc_num.num_reduce_conv), rw([]), @int.int_arith_tac,
  ])
  let low = @tactics.prove(@common.tm((
    #|∀ ty : Typ, ∀ x : Int, ∀ y : Int,
    #|(x < y - int_of_num(1) || (x == y - int_of_num(1) && orderedtyp_lt(ty, Tany64))) ==
    #|  (x + locations_typesize(ty) <= y)
  )), endpoint)
  let high = @tactics.prove(@common.tm((
    #|∀ ty : Typ, ∀ x : Int, ∀ y : Int,
    #|(x - int_of_num(1) < y || (x - int_of_num(1) == y && orderedtyp_lt(Tlong, ty))) == (x <= y)
  )), endpoint)
  let pair = "∀ l : Loc, ∀ l' : Loc, "
  let outside = "(orderedloc_lt(l', orderedloc_diff_low_bound(l)) || orderedloc_lt(orderedloc_diff_high_bound(l), l'))"
  let diff = "loc_diff(l, l')"
  let interval = @tactics.prove(@common.tm(pair + "\{diff} == \{outside}"), seq([
    gens, loc("l"), loc("l'"),
    rw([thm("orderedloc_diff_low_bound"), thm("orderedloc_diff_high_bound"), thm("loc_diff"), lt, low, high]),
    op_meson([registers, strict, slots, thm("orderedslot_lt_not_eq")]),
  ]))
  lemma("orderedloc_outside_interval_diff", pair + "\{outside} → \{diff}", rw([interval]))
  lemma("orderedloc_diff_outside_interval", pair + "\{diff} → \{outside}", rw([interval]))
}

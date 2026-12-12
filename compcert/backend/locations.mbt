// CompCert's backend/Locations.v (v3.18), lines 1–430, by Xavier Leroy
// (INRIA). Copyright INRIA. Distributed under the INRIA Non-Commercial
// License Agreement. See LICENSE.
//
// Differences from Coq:
// - Loc.x and Locmap.x use the loc_ and locmap_ prefixes. In is MEM,
//   and Z.divide is int_divides, as in Memdata.
// - Locations.v's top-level typesize and typesize_pos are
//   locations_typesize and locations_typesize_pos because AST uses
//   the original names for sizes in bytes.
// - Locmap.t is the type abbreviation Locmap_t for (Loc) -> Val.
// - locmap_undef_preserves_vundef is the local assertion P in Locmap.gus.
//
// Omitted Coq declarations:
// - slot_eq, Loc.eq, Loc.diff_dec, Loc.notin_dec and Loc.norepet_dec
//   are decision procedures. HOL's if takes the proposition directly.
// - The locs hint database, Set Implicit Arguments and the scope
//   directive are Coq proof and elaboration settings.
// - IndexedTyp, OrderedTyp, IndexedSlot, OrderedSlot and OrderedLoc
//   (lines 431–586) wait for the passes that use them (Allocation and
//   Stacking).

///|
fn define_locations() -> Unit raise {
  datatype("slot", "enum Slot { Local; Incoming; Outgoing }")
  def(
    "locations_typesize",
    (
      #|∀ ty : Typ, locations_typesize(ty) == (match ty {
      #|  Tint => int_of_num(1); Tlong => int_of_num(2); Tfloat => int_of_num(2);
      #|  Tsingle => int_of_num(1); Tany32 => int_of_num(1); Tany64 => int_of_num(2)
      #|})
    ),
  )
  def(
    "typealign",
    (
      #|∀ ty : Typ, typealign(ty) == (match ty {
      #|  Tint => int_of_num(1);
      #|  Tlong => div(archi_align_int64, int_of_num(4));
      #|  Tfloat => div(archi_align_float64, int_of_num(4));
      #|  Tsingle => int_of_num(1);
      #|  Tany32 => int_of_num(1);
      #|  Tany64 => div(max(archi_align_int64, archi_align_float64), int_of_num(4))
      #|})
    ),
  )
  datatype("loc", "enum Loc { R(Mreg); S(Slot, Int, Typ) }")
  def(
    "loc_type",
    "(loc_type : (Loc) -> Typ)(R(r)) == mreg_type(r) && loc_type(S(sl, pos, ty)) == ty",
  )
  def(
    "loc_diff",
    (
      #|(loc_diff : (Loc, Loc) -> Bool)(R(r1), R(r2)) == !(r1 == r2) &&
      #|loc_diff(R(r1), S(s2, d2, t2)) == T &&
      #|loc_diff(S(s1, d1, t1), R(r2)) == T &&
      #|loc_diff(S(s1, d1, t1), S(s2, d2, t2)) ==
      #|  (!(s1 == s2) || d1 + locations_typesize(t1) <= d2 || d2 + locations_typesize(t2) <= d1)
    ),
  )
  def(
    "loc_notin",
    (
      #|(loc_notin : (Loc, List[Loc]) -> Bool)(l, NIL) == T &&
      #|loc_notin(l, CONS(hd, tl)) == (loc_diff(l, hd) && loc_notin(l, tl))
    ),
  )
  def(
    "loc_disjoint",
    "∀ l1 : List[Loc], ∀ l2 : List[Loc], loc_disjoint(l1, l2) == (∀ x1 : Loc, ∀ x2 : Loc, MEM(x1, l1) → MEM(x2, l2) → loc_diff(x1, x2))",
  )
  relation("loc_norepet", "(List[Loc]) -> Bool", [
    "loc_norepet(NIL)",
    "loc_notin(hd, tl) && loc_norepet(tl) → loc_norepet(CONS(hd, tl))",
  ])
  def(
    "loc_no_overlap",
    "∀ l1 : List[Loc], ∀ l2 : List[Loc], loc_no_overlap(l1, l2) == (∀ r : Loc, MEM(r, l1) → (∀ s : Loc, MEM(s, l2) → r == s || loc_diff(r, s)))",
  )
}

///|
fn prove_locations() -> Unit raise {
  let ty_cases = seq([@tactics.gen_tac, cases_on("ty", "Typ", "typ")])
  let size = thm("locations_typesize")
  let align_defs = [
    thm("typealign"), thm("archi_align_int64"), thm("archi_align_float64"),
  ]
  let reduce = @tactics.conv_tac(@int.int_reduce_conv)
  lemma(
    "locations_typesize_pos",
    "∀ ty : Typ, locations_typesize(ty) > int_of_num(0)",
    seq([ty_cases, rw([size]), reduce]),
  )
  lemma(
    "typealign_pos",
    "∀ ty : Typ, typealign(ty) > int_of_num(0)",
    seq([ty_cases, rw(align_defs), reduce]),
  )
  lemma(
    "typealign_typesize",
    "∀ ty : Typ, int_divides(typealign(ty), locations_typesize(ty))",
    seq([
      @tactics.gen_tac,
      rw([@int.thm("int_divides")]),
      @tactics.exists_tac(@common.tm("div(locations_typesize(ty), typealign(ty))")),
      cases_on("ty", "Typ", "typ"),
      rw([size] + align_defs),
      reduce,
    ]),
  )
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let diff = thm("loc_diff")
  let positive_range = @int.int_arith(@common.tm(
    "∀ d : Int, ∀ sz : Int, sz > int_of_num(0) → !(d + sz <= d)",
  ))
  lemma(
    "loc_same_not_diff",
    "∀ l : Loc, !loc_diff(l, l)",
    seq([
      @tactics.gen_tac,
      cases_on("l", "Loc", "loc"),
      rw([diff]),
      meson([thm("locations_typesize_pos"), positive_range]),
    ]),
  )
  lemma(
    "loc_diff_not_eq",
    "∀ l1 : Loc, ∀ l2 : Loc, loc_diff(l1, l2) → !(l1 == l2)",
    seq([strip, subst_vars(), meson([thm("loc_same_not_diff")])]),
  )
  lemma(
    "loc_diff_sym",
    "∀ l1 : Loc, ∀ l2 : Loc, loc_diff(l1, l2) → loc_diff(l2, l1)",
    seq([
      gens,
      cases_on("l1", "Loc", "loc"),
      cases_on("l2", "Loc", "loc"),
      rw([diff]),
      meson([]),
    ]),
  )
  let notin = thm("loc_notin")
  let mem = @lists.thm("MEM")
  lemma(
    "loc_notin_iff",
    "∀ l : Loc, ∀ ll : List[Loc], loc_notin(l, ll) == (∀ l' : Loc, MEM(l', ll) → loc_diff(l, l'))",
    seq([@tactics.gen_tac, @lists.list_induct_tac, rw([notin, mem]), meson([])]),
  )
  let notin_iff = thm("loc_notin_iff")
  lemma(
    "loc_notin_not_in",
    "∀ l : Loc, ∀ ll : List[Loc], loc_notin(l, ll) → !MEM(l, ll)",
    seq([rw([notin_iff]), meson([thm("loc_same_not_diff")])]),
  )
  let disjoint = thm("loc_disjoint")
  lemma(
    "loc_disjoint_cons_left",
    "∀ a : Loc, ∀ l1 : List[Loc], ∀ l2 : List[Loc], loc_disjoint(CONS(a, l1), l2) → loc_disjoint(l1, l2)",
    seq([rw([disjoint, mem]), meson([])]),
  )
  lemma(
    "loc_disjoint_cons_right",
    "∀ a : Loc, ∀ l1 : List[Loc], ∀ l2 : List[Loc], loc_disjoint(l1, CONS(a, l2)) → loc_disjoint(l1, l2)",
    seq([rw([disjoint, mem]), meson([])]),
  )
  lemma(
    "loc_disjoint_sym",
    "∀ l1 : List[Loc], ∀ l2 : List[Loc], loc_disjoint(l1, l2) → loc_disjoint(l2, l1)",
    seq([rw([disjoint]), meson([thm("loc_diff_sym")])]),
  )
  lemma(
    "loc_in_notin_diff",
    "∀ l1 : Loc, ∀ l2 : Loc, ∀ ll : List[Loc], loc_notin(l1, ll) → MEM(l2, ll) → loc_diff(l1, l2)",
    seq([rw([notin_iff]), meson([])]),
  )
  lemma(
    "loc_notin_disjoint",
    "∀ l1 : List[Loc], ∀ l2 : List[Loc], (∀ x : Loc, MEM(x, l1) → loc_notin(x, l2)) → loc_disjoint(l1, l2)",
    seq([rw([disjoint, notin_iff]), meson([])]),
  )
  lemma(
    "loc_disjoint_notin",
    "∀ l1 : List[Loc], ∀ l2 : List[Loc], ∀ x : Loc, loc_disjoint(l1, l2) → MEM(x, l1) → loc_notin(x, l2)",
    seq([rw([disjoint, notin_iff]), meson([])]),
  )
}

///|
fn define_locmap() -> Unit raise {
  @preterm.new_type_abbrev("locmap_t", @term_syntax.parse_type("(Loc) -> Val"))
  def(
    "locmap_init",
    "∀ x : Val, locmap_init(x) == ((l : Loc) => x)",
  )
  def(
    "locmap_get",
    "∀ l : Loc, ∀ m : Locmap_t, locmap_get(l, m) == m(l)",
  )
  def(
    "locmap_set",
    (
      #|∀ l : Loc, ∀ v : Val, ∀ m : Locmap_t, locmap_set(l, v, m) == ((p : Loc) =>
      #|  if l == p {
      #|    match l { R(r) => v; S(sl, ofs, ty) => val_load_result(chunk_of_type(ty), v) }
      #|  } else { if loc_diff(l, p) { m(p) } else { Vundef } })
    ),
  )
  def(
    "locmap_undef",
    (
      #|(locmap_undef : (List[Loc], Locmap_t) -> Locmap_t)(NIL, m) == m &&
      #|locmap_undef(CONS(l, ll), m) == locmap_undef(ll, locmap_set(l, Vundef, m))
    ),
  )
  def(
    "locmap_getpair",
    (
      #|(locmap_getpair : (Rpair[Loc], Locmap_t) -> Val)(One(l), m) == m(l) &&
      #|locmap_getpair(Twolong(l1, l2), m) == val_longofwords(m(l1), m(l2))
    ),
  )
  def(
    "locmap_setpair",
    (
      #|(locmap_setpair : (Rpair[Mreg], Val, Locmap_t) -> Locmap_t)(One(r), v, m) ==
      #|  locmap_set(R(r), v, m) &&
      #|locmap_setpair(Twolong(hi, lo), v, m) ==
      #|  locmap_set(R(lo), val_loword(v), locmap_set(R(hi), val_hiword(v), m))
    ),
  )
  def(
    "locmap_setres",
    (
      #|(locmap_setres : (Builtin_res[Mreg], Val, Locmap_t) -> Locmap_t)(BR(r), v, m) ==
      #|  locmap_set(R(r), v, m) &&
      #|locmap_setres(BR_none, v, m) == m &&
      #|locmap_setres(BR_splitlong(hi, lo), v, m) ==
      #|  locmap_setres(lo, val_loword(v), locmap_setres(hi, val_hiword(v), m))
    ),
  )
}

///|
fn prove_locmap() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let asm_simp = (facts : Array[@kernel.Thm]) => @simp.asm_simp_tac(@list.List(facts))
  let set = thm("locmap_set")
  lemma(
    "locmap_gss",
    "∀ l : Loc, ∀ v : Val, ∀ m : Locmap_t, locmap_set(l, v, m, l) == (match l { R(r) => v; S(sl, ofs, ty) => val_load_result(chunk_of_type(ty), v) })",
    rw([set]),
  )
  let gss = thm("locmap_gss")
  lemma(
    "locmap_gss_reg",
    "∀ r : Mreg, ∀ v : Val, ∀ m : Locmap_t, locmap_set(R(r), v, m, R(r)) == v",
    rw([gss]),
  )
  lemma(
    "locmap_gss_typed",
    "∀ l : Loc, ∀ v : Val, ∀ m : Locmap_t, val_has_type(v, loc_type(l)) → locmap_set(l, v, m, l) == v",
    seq([
      gens,
      cases_on("l", "Loc", "loc"),
      rw([gss, thm("loc_type")]),
      @tactics.disch_then(h => @tactics.accept_tac(
        @drule.match_mp(thm("load_result_same"))(h),
      )),
    ]),
  )
  let diff_sym = thm("loc_diff_sym")
  lemma(
    "locmap_gso",
    "∀ l : Loc, ∀ v : Val, ∀ m : Locmap_t, ∀ p : Loc, loc_diff(l, p) → locmap_set(l, v, m, p) == m(p)",
    seq([
      gens,
      @tactics.disch_then(h => seq([
        @tactics.assume_tac(h),
        @tactics.assume_tac(@drule.match_mp(thm("loc_diff_not_eq"))(h)),
      ])),
      asm_rw([set]),
    ]),
  )
  let undef = thm("locmap_undef")
  let gso = thm("locmap_gso")
  lemma(
    "locmap_guo",
    "∀ ll : List[Loc], ∀ l : Loc, ∀ m : Locmap_t, loc_notin(l, ll) → locmap_undef(ll, m, l) == m(l)",
    seq([
      @lists.list_induct_tac,
      rw([undef, thm("loc_notin")]),
      strip,
      asm_simp([gso, diff_sym]),
    ]),
  )
  let gss_typed = thm("locmap_gss_typed")
  let has_type = thm("val_has_type")
  lemma(
    "locmap_undef_preserves_vundef",
    "∀ ll : List[Loc], ∀ l : Loc, ∀ m : Locmap_t, m(l) == Vundef → locmap_undef(ll, m, l) == Vundef",
    seq([
      @lists.list_induct_tac,
      rw([undef]),
      strip,
      @tactics.first_x_assum(@tactics.match_mp_tac),
      @tactics.thenl(@class.asm_cases_tac(@common.tm("(h : Loc) == l")), @list.List([
        seq([subst_vars(), asm_simp([gss_typed, has_type])]),
        seq([asm_rw([set]), @class.cond_cases_tac, asm_rw([])]),
      ])),
    ]),
  )
  let mem = @lists.thm("MEM")
  lemma(
    "locmap_gus",
    "∀ ll : List[Loc], ∀ l : Loc, ∀ m : Locmap_t, MEM(l, ll) → locmap_undef(ll, m, l) == Vundef",
    seq([
      @lists.list_induct_tac,
      rw([undef, mem]),
      strip,
      subst_vars(),
      asm_simp([thm("locmap_undef_preserves_vundef"), gss_typed, has_type]),
    ]),
  )
  lemma(
    "locmap_getpair_exten",
    "∀ p : Rpair[Loc], ∀ ls1 : Locmap_t, ∀ ls2 : Locmap_t, (∀ l : Loc, MEM(l, regs_of_rpair(p)) → ls2(l) == ls1(l)) → locmap_getpair(p, ls2) == locmap_getpair(p, ls1)",
    seq([
      gens,
      cases_on("p", "Rpair[Loc]", "rpair"),
      rw([thm("locmap_getpair"), thm("regs_of_rpair"), mem]),
      @tactics.disch_then(h => asm_simp([h])),
    ]),
  )
  lemma(
    "locmap_gpo",
    "∀ p : Rpair[Mreg], ∀ v : Val, ∀ m : Locmap_t, ∀ l : Loc, forall_rpair((r : Mreg) => loc_diff(l, R(r)), p) → locmap_setpair(p, v, m, l) == m(l)",
    seq([
      gens,
      cases_on("p", "Rpair[Mreg]", "rpair"),
      rw([thm("locmap_setpair"), thm("forall_rpair")]),
      strip,
      asm_simp([gso, diff_sym]),
    ]),
  )
}

// CompCert's lib/Intv.v (v3.18): half-open intervals of integers.
//
// Differences from Coq:
// - Intv.x is intv_x; an interval is a pair (Int, Int), as in Coq.
// - The decision procedures (In_dec, empty_dec, disjoint_dec) are HOL's
//   `if` on the propositions and are not ported. Also not ported:
//   elements, in_elements and elements_in (they need CountedLoop, see
//   iteration.mbt), and the section FORALL (forall_rec and forall_dec,
//   decision procedures by Program Fixpoint).

///|
fn define_intv() -> Unit raise {
  let i = "(Int, Int)"
  let _ = def("intv_In", "∀ x : Int, ∀ i : \{i}, intv_In(x, i) == (FST(i) <= x && x < SND(i))")
  let _ = def("intv_empty", "∀ i : \{i}, intv_empty(i) == (FST(i) >= SND(i))")
  let _ = def(
    "intv_disjoint",
    "∀ i : \{i}, ∀ j : \{i}, intv_disjoint(i, j) == (∀ x : Int, intv_In(x, i) → !intv_In(x, j))",
  )
  let _ = def(
    "intv_shift",
    "∀ i : \{i}, ∀ delta : Int, intv_shift(i, delta) == (FST(i) + delta, SND(i) + delta)",
  )
}

///|
fn prove_intv() -> Unit raise {
  let i = "(Int, Int)"
  let defs = [
    thm("intv_In"),
    thm("intv_empty"),
    thm("intv_disjoint"),
    thm("intv_shift"),
    @pair.thm("FST"),
    @pair.thm("SND"),
  ]
  let by_arith = seq([rw(defs), strip(), asm_int_arith()])
  let xi = "∀ x : Int, ∀ i : \{i}, "
  let ij = "∀ i : \{i}, ∀ j : \{i}, "
  let _ = lemma(
    "intv_notin_range",
    xi + "x < FST(i) || x >= SND(i) → !intv_In(x, i)",
    seq([rw(defs), int_arith()]),
  )
  let _ = lemma(
    "intv_range_notin",
    xi + "!intv_In(x, i) && FST(i) < SND(i) → x < FST(i) || x >= SND(i)",
    seq([rw(defs), int_arith()]),
  )
  let _ = lemma("intv_is_notempty", "∀ i : \{i}, FST(i) < SND(i) → !intv_empty(i)", seq([rw(defs), int_arith()]))
  let _ = lemma("intv_empty_notin", xi + "intv_empty(i) → !intv_In(x, i)", seq([rw(defs), int_arith()]))
  let _ = lemma("intv_in_notempty", xi + "intv_In(x, i) → !intv_empty(i)", seq([rw(defs), int_arith()]))
  let _ = lemma("intv_disjoint_sym", ij + "intv_disjoint(i, j) → intv_disjoint(j, i)", seq([rw(defs), meson([])]))
  let _ = lemma(
    "intv_empty_disjoint_r",
    ij + "intv_empty(j) → intv_disjoint(i, j)",
    seq([rw(defs), strip(), asm_int_arith()]),
  )
  let _ = lemma(
    "intv_empty_disjoint_l",
    ij + "intv_empty(i) → intv_disjoint(i, j)",
    seq([rw(defs), strip(), asm_int_arith()]),
  )
  let _ = lemma(
    "intv_disjoint_range",
    ij + "SND(i) <= FST(j) || SND(j) <= FST(i) → intv_disjoint(i, j)",
    seq([rw(defs), strip(), asm_int_arith()]),
  )
  // the disjointness of two nonempty intervals, at the larger of their
  // lower bounds
  let witness = seq([
    rw(defs),
    strip(),
    @tactics.first_x_assum(th => @tactics.mp_tac(@bool.ispec(tm("max(FST((i : \{i})), FST((j : \{i})))"), th))),
    asm_int_arith(),
  ])
  let _ = lemma(
    "intv_range_disjoint",
    ij + "intv_disjoint(i, j) → intv_empty(i) || intv_empty(j) || SND(i) <= FST(j) || SND(j) <= FST(i)",
    witness,
  )
  let _ = lemma(
    "intv_range_disjoint'",
    ij + "intv_disjoint(i, j) && FST(i) < SND(i) && FST(j) < SND(j) → SND(i) <= FST(j) || SND(j) <= FST(i)",
    witness,
  )
  let xid = "∀ x : Int, ∀ i : \{i}, ∀ delta : Int, "
  let _ = lemma("intv_in_shift", xid + "intv_In(x, i) → intv_In(x + delta, intv_shift(i, delta))", by_arith)
  let _ = lemma("intv_in_shift_inv", xid + "intv_In(x, intv_shift(i, delta)) → intv_In(x - delta, i)", by_arith)
}

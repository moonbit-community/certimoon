// A failed validation has no cost candidate. The strict comparison gives
// fixed codes priority on a tie. Both compressed choices use the same
// carry-aware charge and stored-block fallback.

///|
fn standard_cost_rules() -> Unit raise {
  def_q(
    "dynamic_price",
    q(
      (
        #|dynamic_price(ncl, runs, payload, ll) ==
        #|  17 + 3 * ncl + runs + payload + EL(256, (ll : List[Num]))
      ),
    ),
  )
  lift_standard_best()
  lift_standard_type()
  let _ = lemma_q(
    "standard_dynamic_choice",
    q(
      (
        #|∀ valid : Bool, ∀ r : Num, ∀ n : Num, ∀ f : Num, ∀ d : Num,
        #|  (standard_type(valid, r, n, f, d) == 2) ==
        #|    (valid && d < f && d < 8 * (n + 5) && r + d < 8 * fast_stored_size(r, n))
      ),
    ),
    seq([
      gz_gen,
      rw([thm("standard_type"), thm("standard_best"), thm("fast_use_fixed")]),
      cases_q(q("valid && d < f")),
      arw([]),
      gz_split([]),
      store_calc,
      @meson.asm_meson_tac(ths([])),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "standard_fallback",
    q(
      (
        #|∀ valid : Bool, ∀ r : Num, ∀ n : Num, ∀ f : Num, ∀ d : Num,
        #|  !(valid && d < f) →
        #|  standard_type(valid, r, n, f, d) == (if fast_use_fixed(r, n, f) {1} else {0})
      ),
    ),
    seq([gz_strip, arw([thm("standard_type"), thm("standard_best")])]),
  )
  let _ = lemma_q(
    "standard_deflate_bound",
    q(
      (
        #|∀ n : Num,
        #|  ∀ valid : (Num) -> Bool, ∀ fixed : (Num) -> Num, ∀ proposal : (Num) -> Num,
        #|    ∀ h : Num, ∀ t : Num,
        #|    fast_budget(store_extra(n), n, (i : Num) =>
        #|    standard_best((valid : (Num) -> Bool)(i), (fixed : (Num) -> Num)(i),
        #|    (proposal : (Num) -> Num)(i)), h, 0) + t <= deflate_bound(n, h + t)
      ),
    ),
    seq([gz_gen, @tactics.match_accept_tac(thm("fast_deflate_bound"))]),
    kind="theorem",
    doc="The exact stored bound suffices for any sequence of validated dynamic prices, fixed prices and failed proposals, including any partial final byte.",
  )
}

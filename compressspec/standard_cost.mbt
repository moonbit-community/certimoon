// A failed validation has no cost candidate. The strict comparison gives
// fixed codes priority on a tie. Both compressed choices use the same
// carry-aware charge and stored-block fallback.

///|
fn standard_cost_rules() -> Unit raise {
  def("dynamic_price","dynamic_price(ncl,runs,payload,ll) == 17+3*ncl+runs+payload+EL(256,(ll : \{ns}))")
  def("standard_best","standard_best(valid,f,d) == (if valid && d < f {d} else {f})")
  def("standard_type","standard_type(valid,r,n,f,d) == (if fast_use_fixed(r,n,standard_best(valid,f,d)) {"+
    "if valid && d < f {2} else {1}} else {0})")
  let _ = lemma("standard_dynamic_choice","∀ valid : Bool, ∀ r : Num, ∀ n : Num, ∀ f : Num, ∀ d : Num, "+
    "(standard_type(valid,r,n,f,d) == 2) == (valid && d < f && d < 8*(n+5) && r+d < 8*fast_stored_size(r,n))",
    seq([gz_gen,rw([thm("standard_type"),thm("standard_best"),thm("fast_use_fixed")]),
      @class.asm_cases_tac(tm("(valid : Bool) && (d : Num) < (f : Num)")),arw([]),gz_split([]),store_calc,
      @meson.asm_meson_tac(ths([]))]),kind="theorem")
  let _ = lemma("standard_fallback","∀ valid : Bool, ∀ r : Num, ∀ n : Num, ∀ f : Num, ∀ d : Num, "+
    "!(valid && d < f) → standard_type(valid,r,n,f,d) == (if fast_use_fixed(r,n,f) {1} else {0})",
    seq([gz_strip,arw([thm("standard_type"),thm("standard_best")])]))
  let best = "(i : Num) => standard_best((valid : (Num) -> Bool)(i),(fixed : (Num) -> Num)(i),(proposal : (Num) -> Num)(i))"
  let _ = lemma("standard_deflate_bound","∀ n : Num, ∀ valid : (Num) -> Bool, ∀ fixed : (Num) -> Num, ∀ proposal : (Num) -> Num, "+
    "∀ h : Num, ∀ t : Num, fast_budget(store_extra(n),n,\{best},h,0)+t <= deflate_bound(n,h+t)",
    seq([gz_gen,@tactics.match_accept_tac(thm("fast_deflate_bound"))]),kind="theorem",
    doc="The exact stored bound suffices for any sequence of validated dynamic prices, fixed prices and failed proposals, including any partial final byte.")
}

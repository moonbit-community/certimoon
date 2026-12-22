// The hash table and the particular choice of tokens are irrelevant
// for this bound. Each block may offer any fixed bit count at all.

///|
fn fixed_bound_rules() -> Unit raise {
  let a = @arith.thm
  let r = "(r : Num)"
  let b = "(b : Num)"
  let div8 = (t : String)=>@tactics.mp_tac(@bool.ispecl(@list.List([tm(t),tm("8")]),a("DIVISION")))
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  def("fast_stored_size","fast_stored_size(r,n) == n+5+(if 5 < r { 1 } else { 0 })")
  def("fast_use_fixed","fast_use_fixed(r,n,b) == (b < 8*(n+5) && r+b < 8*fast_stored_size(r,n))")
  def("fast_cost","fast_cost(last,r,n,b) == (if fast_use_fixed(r,n,b) { "+
    "if last { (DIV(r+b+7,8),0) } else { (DIV(r+b,8),MOD(r+b,8)) } } else { (fast_stored_size(r,n),0) })")
  let out = "fast_cost(last,r,n,b)"
  let _ = lemma("fast_cost_bound","∀ last : Bool, ∀ r : Num, ∀ q : Num, ∀ m : Num, ∀ n : Num, ∀ b : Num, "+
    "r < 8 && 8*q+r <= 8*m → SND(\{out}) < 8 && 8*(q+FST(\{out}))+SND(\{out}) <= 8*(m+n+5) && "+
    "(last → SND(\{out}) == 0)",
    seq([gz_gen,@tactics.disch_tac,
      have("5 < (r : Num) → (q : Num)+1 <= (m : Num)",@int.asm_arith_tac),div8("\{r}+\{b}"),div8("\{r}+\{b}+7"),
      rw([thm("fast_cost"),thm("fast_use_fixed"),thm("fast_stored_size")]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac,arw(pair)])),rw([a("ADD_CLAUSES"),arith("∀ x : Num, ∀ y : Num, (8*x <= 8*y) == (x <= y)")]),@int.asm_arith_tac]),
    kind="theorem",doc="A carry of six or seven bits can cost a sixth stored header byte. Any nonzero carry has already saved at least one whole byte.")
  let f = "(f : (Num) -> Num)"
  let base = "fast_cost(true,r,n,f(0))"
  let step = "fast_cost(false,r,32768,f(SUC(k)))"
  prim("fast_budget","fast_budget(0,n,\{f},q,r) == q+FST(\{base}) && "+
    "fast_budget(SUC(k),n,f,q,r) == fast_budget(k,n-32768,f,q+FST(\{step}),SND(\{step}))")
  let q = "(q : Num)"
  let m = "(m : Num)"
  let n = "(n : Num)"
  let j = "(k : Num)"
  let _ = lemma("fast_budget_bound","∀ k : Num, ∀ n : Num, ∀ f : (Num) -> Num, ∀ q : Num, ∀ r : Num, ∀ m : Num, "+
    "32768*k <= n && r < 8 && 8*q+r <= 8*m → fast_budget(k,n,f,q,r) <= m+n+5*(k+1)",
    @tactics.thenl(@nums.induct_tac,@list.List([
      seq([gz_strip,fixed_fact("fast_cost_bound",["true",r,q,m,n,"\{f}(0)"],arw([])),
        rw([thm("fast_budget")]),@int.asm_arith_tac]),
      seq([gz_strip,
        fixed_fact("fast_cost_bound",["false",r,q,m,"32768","\{f}(SUC(\{j}))"],arw([])),
        @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([
          "\{n}-32768",f,"\{q}+FST(fast_cost(false,\{r},32768,\{f}(SUC(\{j}))))",
          "SND(fast_cost(false,\{r},32768,\{f}(SUC(\{j}))))","\{m}+32768+5",
        ].map(tm)),t))),
        rw([thm("fast_budget")]),@int.asm_arith_tac]),
    ])))
  let _ = lemma("fast_deflate_bound","∀ n : Num, ∀ f : (Num) -> Num, ∀ h : Num, ∀ t : Num, "+
    "fast_budget(store_extra(n),n,f,h,0)+t <= deflate_bound(n,h+t)",
    seq([gz_gen,@tactics.mp_tac(at("fast_budget_bound",["store_extra(\{n})",n,f,"(h : Num)","0","(h : Num)"])),
      rw([thm("store_bound_extra"),thm("store_extra_range"),a("ADD_CLAUSES"),arith("0 < 8")]),@int.arith_tac]),
    kind="theorem")
}

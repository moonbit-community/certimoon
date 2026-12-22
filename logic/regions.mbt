// A finite list in logical order. No sorting, gaps or alignment requirement.
// The same concrete remainder heap can be used before and after a call.

///|
fn prove_regions() -> Unit raise {
  let region = "(Num,List[\{w8}])"
  let regions = "List[\{region}]"
  let rs = "(rs : \{regions})"
  let f = "(f : \{heap})"
  let r = "(r : \{region})"
  let rw = (ts : Array[@kernel.Thm]) => @simp.rewrite_tac(ths(ts))
  let arw = (ts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(ths(ts))
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  def("region_bytes", "region_bytes(\{r}) == pts_heap(FST(r),SND(r))")
  def(
    "region_heap",
    "region_heap(\{rs},\{f}) == ITLIST(\{r} => (h : \{heap}) => hunion(region_bytes(r),h),rs,f)",
  )
  def(
    "region_cells",
    "region_cells(\{rs},(fr : \{hprop})) == ITLIST(\{r} => (p : \{hprop}) => star(pts(FST(r),SND(r)),p),rs,fr)",
  )
  def(
    "region_image",
    "region_image(\{rs},\{f},(m : \{mem_ty})) == (PAIRWISE(\{r} => (s : \{region}) => hdisj(region_bytes(r),region_bytes(s)),rs) && ALL(\{r} => hdisj(region_bytes(r),f),rs) && heap_of(m) == region_heap(rs,f))",
    doc="The regions are pairwise disjoint and disjoint from f. Their union with f accounts for every byte of memory, including the bytes in gaps.",
  )
  let fold = [thm("region_cells"), thm("region_heap"), @lists.thm("ITLIST")]
  let nil = lemma(
    "pts_nil",
    "∀ a : Num, pts(a,NIL) == emp",
    seq([
      gen,
      rw([thm("pts"), thm("emp"), thm("pts_heap"), @lists.thm("LENGTH"),
        @arith.thm("ADD_CLAUSES"), arith("∀ a : Num, ∀ x : Num, !(a <= x && x < a)")]),
      @tactics.abs_tac,
      rw([@class.thm("FUN_EQ_THM")]),
    ]),
  )
  let left = lemma(
    "star_emp_l",
    "∀ p : \{hprop}, star(emp,p) == p",
    seq([gen, @simp.once_rewrite_tac(ths([thm("star_comm")])),
      rw([@class.thm("FUN_EQ_THM"), thm("star_emp_r")])]),
  )
  let _ = lemma(
    "region_empty",
    "∀ a : Num, ∀ rs : \{regions}, ∀ fr : \{hprop}, region_cells(CONS((a,NIL),rs),fr) == region_cells(rs,fr)",
    seq([
      gen,
      rw(fold + [@pair.thm("FST"), @pair.thm("SND"), nil, left]),
    ]),
  )
  // Adjacent transpositions at any depth generate all finite permutations.
  let _ = lemma(
    "region_swap",
    "∀ pre : \{regions}, ∀ r : \{region}, ∀ s : \{region}, ∀ rs : \{regions}, ∀ fr : \{hprop}, region_cells(APPEND(pre,CONS(r,CONS(s,rs))),fr) == region_cells(APPEND(pre,CONS(s,CONS(r,rs))),fr)",
    rw(fold + [@lists.thm("ITLIST_APPEND"), thm("star_left_comm")]),
  )
  let apart = lemma(
    "hdisj_region_heap",
    "∀ rs : \{regions}, ∀ p : \{heap}, ∀ f : \{heap}, hdisj(p,region_heap(rs,f)) == (ALL(\{r} => hdisj(p,region_bytes(r)),rs) && hdisj(p,f))",
    seq([
      rw([thm("region_heap")]),
      @lists.list_induct_tac,
      arw([@lists.thm("ITLIST"), @lists.thm("ALL"), thm("hdisj_union_r"), @theorems.thm("CONJ_ASSOC")]),
    ]),
  )
  let unfold = lemma(
    "region_cons",
    "∀ r : \{region}, ∀ rs : \{regions}, ∀ p : \{hprop}, ∀ f : \{heap}, region_cells(NIL,p) == p && region_cells(CONS(r,rs),p) == star(pts(FST(r),SND(r)),region_cells(rs,p)) && region_heap(NIL,f) == f && region_heap(CONS(r,rs),f) == hunion(region_bytes(r),region_heap(rs,f))",
    rw(fold),
  )
  let exact = "(h : \{heap}) => h == \{f}"
  let reconstruct = lemma(
    "region_reconstruct",
    "∀ rs : \{regions}, ∀ f : \{heap}, ∀ h : \{heap}, region_cells(rs,\{exact})(h) == (PAIRWISE(\{r} => (s : \{region}) => hdisj(region_bytes(r),region_bytes(s)),rs) && ALL(\{r} => hdisj(region_bytes(r),f),rs) && h == region_heap(rs,f))",
    seq([
      @lists.list_induct_tac,
      gen,
      arw([unfold, @lists.thm("PAIRWISE"), @lists.thm("ALL"), thm("star"), thm("pts"), @equal.gsym(thm("region_bytes"))]),
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
      rw([apart]),
      @tactics.eq_tac,
      @tactics.repeat_tac(@tactics.strip_tac),
      arw([]),
    ]),
  )
  let _ = lemma(
    "region_whole",
    "∀ rs : \{regions}, ∀ f : \{heap}, ∀ m : \{mem_ty}, region_cells(rs,\{exact})(heap_of(m)) == region_image(rs,f,m)",
    rw([reconstruct, thm("region_image")]),
  )
  let outside = lemma(
    "region_outside",
    "∀ rs : \{regions}, ∀ f : \{heap}, ∀ x : Num, ALL(\{r} => region_bytes(r,x) == NONE,rs) → region_heap(rs,f,x) == f(x)",
    seq([
      @lists.list_induct_tac,
      rw([unfold, @lists.thm("ALL"), thm("hunion")]),
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.asm_simp_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "region_preserve",
    "∀ rs : \{regions}, ∀ ss : \{regions}, ∀ f : \{heap}, ∀ m : \{mem_ty}, ∀ m2 : \{mem_ty}, ∀ x : Num, region_image(rs,f,m) && region_image(ss,f,m2) && ALL(\{r} => region_bytes(r,x) == NONE,APPEND(rs,ss)) → heap_of(m2,x) == heap_of(m,x)",
    seq([
      rw([thm("region_image"), @lists.thm("ALL_APPEND")]),
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.asm_simp_tac(ths([outside])),
    ]),
  )
}

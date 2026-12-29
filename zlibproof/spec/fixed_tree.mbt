///|
fn fixed_tree_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let _ = lemma("fixed_filter","∀ n : Num, ∀ x : Num, ∀ d : Num, "+
    "LENGTH(FILTER((j : Num) => j == d,REPLICATE(n,x))) == (if x == d { n } else { 0 })",
    seq([@nums.induct_tac,gz_gen,@class.asm_cases_tac(tm("(x : Num) == (d : Num)")),
      arw([l("REPLICATE"),l("FILTER"),l("LENGTH")])]))
  let _ = lemma("fixed_ranks","∀ n : Num, ∀ x : Num, ∀ l : \{ns}, ∀ d : Num, ∀ r : Num, ∀ i : Num, "+
    "symbol_at(APPEND(REPLICATE(n,x),l),d,r,i) == (if x == d { if r < n { i+r } "+
    "else { symbol_at(l,d,r-n,i+n) } } else { symbol_at(l,d,r,i+n) })",
    seq([@nums.induct_tac,
      rw([l("REPLICATE"),l("APPEND"),thm("symbol_at"),a("ADD_CLAUSES"),a("SUB_0"),arith("∀ r : Num, !(r < 0)")]),
      gz_gen,@class.asm_cases_tac(tm("(x : Num) == (d : Num)")),arw([]),
      gz_split([]),@tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      rw([arith("∀ r : Num, ∀ n : Num, r-1-n == r-SUC(n) && r+1+n == SUC(r+n)")])]))
  let sym = thm("fixed_ranks")
  let last = @simp.rewrite_rule(ths([l("APPEND_NIL")]))(
    @bool.ispecl(@list.List(["(n : Num)","(x : Num)","(NIL : \{ns})"].map(tm)),sym))
  let blocks = [("fixed_litlen_lengths",7,0,24),("fixed_litlen_lengths",8,48,152),
    ("fixed_litlen_lengths",9,400,112),("fixed_dist_lengths",5,0,32)]
  for (lens,w,lo,num) in blocks {
    let mut d = "0"
    for _ in 0..<w { d = "SUC(\{d})" }
    let _ = lemma("fixed_slots_\{w}",
      "first(\{lens},\{w}) == \{lo} && count(\{lens},\{w}) == \{num}",
      seq([rw([arith("\{w} == \{d}"),thm("first"),thm("count"),thm(lens),
        l("FILTER_APPEND"),l("LENGTH_APPEND"),thm("fixed_filter")]),
        store_calc,rw([]),store_calc,rw([])]))
    let offset = match w { 7 => "256+r"; 8 => "if r < 144 { r } else { r+136 }"; 9 => "144+r"; _ => "r" }
    let _ = lemma("fixed_symbol_\{w}",
      "∀ r : Num, r < \{num} → symbol_at(\{lens},\{w},r,0) == (\{offset})",
      seq([gz_strip,rw([thm(lens),sym,@bool.gen_all(last)]),store_calc,
        rw([]),gz_split([]),@int.asm_arith_tac]))
  }
  fixed_search_rules()
}

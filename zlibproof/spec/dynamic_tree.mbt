// Rank within one length class is the frequency of that length in the
// preceding symbols. This makes the incrementing next-code table explicit.

///|
fn dynamic_tree_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let ls = "(ls : \{ns})"
  let w = "(w : Num)"
  let i = "(i : Num)"
  let p = "(p : Num)"
  let ip = "(input : \{bs})"
  let d = "(d : Num)"
  let b = "(b : Num)"
  let width = "EL(\{i},\{ls})"
  let rank = "count(widths_take(\{i},\{ls}),\{w})"
  let _ = lemma("dynamic_symbol_rank","∀ ls : \{ns}, ∀ i : Num, ∀ w : Num, ∀ b : Num, "+
    "i < LENGTH(ls) && EL(i,ls) == w && !(w == 0) → "+
    "\{rank} < count(ls,w) && symbol_at(ls,w,\{rank},b) == b+i",
    @tactics.thenl(@lists.list_induct_tac,@list.List([
      rw([l("LENGTH"),arith("∀ i : Num, !(i < 0)")]),
      seq([gz_gen,@tactics.struct_cases_tac(@bool.spec(tm(i),@nums.thm("num_CASES"))),
        rw([l("LENGTH"),l("EL"),l("TL"),l("HD"),thm("widths_take"),a("LT_SUC")]),
        @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
        @tactics.try_tac(@tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List(
          ["(n : Num)",w,"\{b}+1"].map(tm)),t)))),
        arw([thm("count"),l("FILTER"),l("LENGTH"),thm("symbol_at")]),
        @class.asm_cases_tac(tm("(h : Num) == \{w}")),
        arw([l("LENGTH"),@nums.thm("NOT_SUC"),arith("∀ j : Num, SUC(j)-1 == j"),
          arith("∀ j : Num, ∀ b : Num, b+SUC(j) == b+1+j")]),@int.asm_arith_tac]),
    ])))
  let _ = lemma("dynamic_kraft_prefix","∀ k : Num, ∀ ls : \{ns}, ∀ w : Num, "+
    "code_space(ls,w+k) <= EXP(2,w+k) → code_space(ls,w) <= EXP(2,w)",
    seq([@nums.induct_tac,rw([a("ADD_CLAUSES")]),gz_gen,@tactics.disch_tac,
      @tactics.first_x_assum(t=>@tactics.match_mp_tac(t)),
      @tactics.pop_assum(t=>@tactics.mp_tac(t)),rw([thm("code_space"),thm("first"),a("EXP")]),@int.arith_tac]))
  let all = @equal.gsym(l("ALL_EL"))
  let _ = lemma("dynamic_tree_space","∀ ls : \{ns}, ∀ i : Num, ∀ w : Num, ∀ d : Num, "+
    "(tree_complete(ls,d) || tree_singleton(ls)) && 1 <= d && i < LENGTH(ls) && EL(i,ls) == w && !(w == 0) → "+
    "w <= d && code_space(ls,w) <= EXP(2,w)",
    seq([rw([thm("tree_complete"),thm("tree_singleton"),all]),gz_strip,
      @tactics.first_assum(t=>@tactics.assume_tac(@bool.mp(@bool.spec(tm(i),t),@kernel.assume_rule(tm("\{i} < LENGTH(\{ls})"))))),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@kernel.assume_rule(tm("\{width} == \{w}"))]))),
      @tactics.first(@list.List([
        @logic.solve(@int.asm_arith_tac),
        @logic.solve(seq([@tactics.mp_tac(at("dynamic_kraft_prefix",["\{d}-\{w}",ls,w])),
          have("\{w}+(\{d}-w) == d",@int.asm_arith_tac),arw([a("LE_REFL")])])),
        seq([have("\{w} == SUC(0)",@int.asm_arith_tac),
          @tactics.pop_assum(t=>rw([t,thm("code_space"),thm("first"),a("EXP"),
            arith("SUC(0) == 1")])),store_calc,arw([arith("1 == SUC(0)"),thm("first")]),arw([thm("count")]),@int.asm_arith_tac]),
      ]))]))
  let code = "first(\{ls},\{w})+\{rank}"
  let _ = lemma("dynamic_code_inverse","∀ ls : \{ns}, ∀ i : Num, ∀ w : Num, ∀ d : Num, "+gz_vars+
    "(tree_complete(ls,d) || tree_singleton(ls)) && 1 <= d && i < LENGTH(ls) && EL(i,ls) == w && !(w == 0) && "+
    "fixed_field(input,p,w,reverse_bits(w,\{code})) → decode_symbol(input,p,ls,d) == (i,p+w)",
    seq([gz_gen,@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      fixed_fact("dynamic_tree_space",[ls,i,w,d],arw([])),
      fixed_fact("dynamic_symbol_rank",[ls,i,w,"0"],arw([])),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("code_space"),thm("fixed_field"),a("ADD_CLAUSES")]))),
      @logic.split_conjs(),@tactics.mp_tac(at("canonical_code_inverse",["\{w}-1",ip,p,ls,"\{d}-\{w}",code])),
      have("SUC(\{w}-1) == w && w+(\{d}-w) == d && (\{code})-first(ls,w) == \{rank}",@int.asm_arith_tac),
      @logic.split_conjs(),arw([]),@tactics.ants_tac,@int.asm_arith_tac]),kind="theorem")
  def("dynamic_code","dynamic_code(\{ls},\{i}) == reverse_bits(\{width},first(ls,\{width})+count(widths_take(i,ls),\{width}))")
  def("dynamic_symbol","dynamic_symbol(input,p,\{ls},i) == (i < LENGTH(ls) && !(EL(i,ls) == 0) && "+
    "fixed_field(input,p,EL(i,ls),dynamic_code(ls,i)))")
  let _ = lemma("dynamic_symbol_inverse","∀ ls : \{ns}, ∀ i : Num, ∀ d : Num, "+gz_vars+
    "(tree_complete(ls,d) || tree_singleton(ls)) && 1 <= d && dynamic_symbol(input,p,ls,i) → "+
    "decode_symbol(input,p,ls,d) == (i,p+EL(i,ls)) && !(p+EL(i,ls) == 0)",
    seq([rw([thm("dynamic_symbol"),thm("dynamic_code")]),gz_strip,
      @tactics.first(@list.List([@logic.solve(@int.asm_arith_tac),
        seq([@tactics.match_mp_tac(thm("dynamic_code_inverse")),arw([])])]))]),kind="theorem",
    doc="For any complete or singleton tree of positive depth, the symbol's reversed canonical field suffices. No condition constrains bits beyond that field.")
}

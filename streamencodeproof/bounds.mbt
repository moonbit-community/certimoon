// A return to the head of the loop either closes the stream or slides
// a full block. Count bytes still in the call AND already buffered. This
// also handles the zero-byte fill when Continue left a full block.

///|
fn bounds() -> Unit raise {
  let n = "(n : Num)"
  let pos = "(pos : Num)"
  let r = "(r : Num)"
  let cost = "fast_cost(last,r,n,b)"
  let _ = lemma("se_pending_bound",
    "∀ last : Bool, ∀ r : Num, ∀ n : Num, ∀ b : Num, ∀ tail : Num, "+
    "r < 8 && n <= 32768 && tail <= 8 → "+
    "FST(\{cost}) <= 32774 && FST(\{cost}) <= 32792 && "+
    "FST(\{cost})+tail <= 32800 && SND(\{cost}) < 8 && (last → SND(\{cost}) == 0)",
    seq([gen,@tactics.disch_tac,
      @tactics.mp_tac(at("fast_cost_bound",["(last : Bool)",r,"0","1",n,"(b : Num)"])),
      @class.asm_cases_tac(tm("(last : Bool)")),arw([]),@int.asm_arith_tac]),kind="theorem")
  def("se_min","se_min(x,y) == (if x <= y { x } else { y })")
  let split = seq([gen,rw([thm("se_min")]),@class.cond_cases_tac,@int.asm_arith_tac])
  let k = "se_min(n,32768-pos)"
  let _ = lemma("se_fill_progress",
    "∀ pos : Num, ∀ n : Num, pos <= 32768 → \{k} <= n && pos+\{k} <= 32768 && "+
    "(\{k} < n → pos+\{k} == 32768 && (n-\{k})+32768 == n+pos)",split,kind="theorem")
  let d = "se_min(room,end-off)"
  let _ = lemma("se_drain_progress",
    "∀ off : Num, ∀ end : Num, ∀ room : Num, off <= end && end <= 32800 → "+
    "off+\{d} <= end && \{d} <= room && (off+\{d} < end → \{d} == room)",split,kind="theorem")
  def("se_rank","se_rank(n,pos,(running : Bool)) == (if running { n+pos+1 } else { 0 })")
  let _ = lemma("se_loop_descent",
    "∀ pos : Num, ∀ n : Num, pos <= 32768 → "+
    "se_rank(0,0,false) < se_rank(n,pos,true) && "+
    "(\{k} < n → se_rank(n-\{k},0,true)+32768 == se_rank(n,pos,true))",
    seq([gen,@tactics.mp_tac(at("se_fill_progress",[pos,n])),rw([thm("se_rank")]),@int.arith_tac]),
    kind="theorem",doc="Both paths back to the loop head decrease a natural measure, independently of the output capacity.")
  let _ = lemma("se_layout","∀ history : Num, ∀ pos : Num, ∀ off : Num, ∀ end : Num, "+
    "∀ work : Num, ∀ total : Num, history <= 32768 && pos <= 32768 && off <= end && "+
    "end <= 32800 && 98592+work <= total → 256 <= 33024-history && "+
    "33024-history+history == 33024 && 33024+pos <= 65792 && "+
    "65792+off <= 65792+end && 65792+end <= 98592 && 98592+work <= total",
    @int.arith_tac)
}

///|
fn price_witness() -> Unit raise {
  let n = "(n : Num)"
  let p = "(p : Num)"
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  let eq = lemma("se_store_price","∀ last : Bool, ∀ p : Num, ∀ n : Num, "+
    "n <= p → fast_cost(last,0,n,8*(p+5)) == (n+5,0)",
    seq([strip,have("!(8*(\{p}+5) < 8*(\{n}+5))",@int.asm_arith_tac),
      arw([thm("fast_cost"),thm("fast_use_fixed"),thm("fast_stored_size"),arith("!(5 < 0)"),@arith.thm("ADD_CLAUSES")])]))
  let f = "((i : Num) => 8*(p+5))"
  let _ = lemma("se_budget_exact","∀ k : Num, ∀ n : Num, ∀ p : Num, ∀ q : Num, "+
    "32768*k <= n && n <= p && 32768 <= p → fast_budget(k,n,\{f},q,0) == q+n+5*(k+1)",
    @tactics.thenl(@nums.induct_tac,@list.List([
      seq([strip,@tactics.mp_tac(@bool.ispecl(@list.List(["true",p,n].map(tm)),eq)),
        arw([]),@tactics.disch_then(t=>rw([thm("fast_budget"),t,..pair])),@int.arith_tac]),
      seq([strip,@tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([
        "\{n}-32768",p,"(q : Num)+(32768+5)"].map(tm)),t))),
        @tactics.mp_tac(@bool.ispecl(@list.List(["false",p,"32768"].map(tm)),eq)),arw([]),
        @tactics.disch_then(t=>rw([thm("fast_budget"),t,..pair])),@int.asm_arith_tac]),
    ])))
  let _ = lemma("se_budget_witness","∀ n : Num, ∀ len : Num, len <= deflate_bound(n,0) → "+
    "(∃ f : (Num) -> Num, len <= fast_budget(store_extra(n),n,f,0,0))",
    seq([strip,@tactics.exists_tac(tm("(i : Num) => 8*((\{n}+32768)+5)")),
      @tactics.mp_tac(at("se_budget_exact",["store_extra(\{n})",n,"\{n}+32768","0"])),
      @tactics.mp_tac(at("store_extra_range",[n])),
      @tactics.undisch_tac(tm("(len : Num) <= deflate_bound(\{n},0)")),
      rw([thm("store_bound_extra")]),@int.arith_tac]))
}

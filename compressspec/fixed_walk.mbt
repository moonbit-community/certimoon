// A valid output describes its source bytes in forward order. Intermediate
// commands must stay within the bit and source bounds of this particular
// member. The last command ends the member without consuming the suffix.

///|
fn fixed_walk_rules() -> Unit raise {
  let l = @lists.thm
  let ip = "(input : \{bs})"
  let seed = "(seed : \{bs})"
  let xs = "(xs : \{bs})"
  let s = "(s : ZState)"
  let cap = "(cap : Num)"
  let args = "∀ input : \{bs}, ∀ seed : \{bs}, ∀ xs : \{bs}, ∀ s : ZState, "
  let endstate = "ZState(q,REVERSE(xs),Header)"
  def("fast_range","fast_range(input,seed,\{xs},s,stop,t) == (fast_emit(input,seed,s,stop,t) && "+
    "cursor(s) < cursor(t) && cursor(t) <= 8*LENGTH(input) && produced(s) <= produced(t) && produced(t) <= LENGTH(xs))")
  let _ = lemma("fast_commit",args+"∀ stop : Bool, ∀ t : ZState, ∀ cap : Num, "+
    "fast_range(input,seed,xs,s,stop,t) && LENGTH(xs) <= cap → "+
    "seed_step(seed,SOME(cap),32768,input,s) == (if stop { Halt(Ok(REVERSE(history(t)),cursor(t))) } else { Next(t) })",
    seq([rw([thm("fast_range")]),gz_strip,
      have("produced((t : ZState)) <= \{cap}",@int.asm_arith_tac),
      rw([thm("seed_step")]),store_simp([thm("fast_emit_inverse")]),
      arw([@pair.thm("FST"),@pair.thm("SND"),thm("commit_command"),thm("advances"),thm("within_limit")])]))
  prim("fast_path","fast_path(0,input,seed,xs,s,q) == fast_range(input,seed,xs,s,true,\{endstate}) && "+
    "fast_path(SUC(k),input,seed,xs,s,q) == (∃ t : ZState, fast_range(input,seed,xs,s,false,t) && fast_path(k,input,seed,xs,t,q))")
  let _ = lemma("fast_walk","∀ k : Num, "+args+"∀ q : Num, ∀ cap : Num, ∀ r : Num, "+
    "fast_path(k,input,seed,xs,s,q) && LENGTH(xs) <= cap → "+
    "seed_walk(SUC(k+r),seed,SOME(cap),32768,input,s) == Ok(xs,q)",
    @tactics.thenl(seq([@nums.induct_tac,rw([thm("fast_path"),@arith.thm("ADD_CLAUSES")]),gz_strip,
      @simp.once_rewrite_tac(ths([thm("seed_walk")])),
    ]),@list.List([
        seq([fixed_fact("fast_commit",[ip,seed,xs,s,"true","ZState((q : Num),REVERSE(\{xs}),Header)",cap],arw([])),
          arw([thm("resume_walk"),thm("history"),thm("cursor"),l("REVERSE_REVERSE")])]),
        seq([fixed_fact("fast_commit",[ip,seed,xs,s,"false","(t : ZState)",cap],arw([])),
          arw([thm("resume_walk")]),store_simp([])]),
      ])),kind="theorem")
}

///|
fn fixed_inflate_rules() -> Unit raise {
  let l = @lists.thm
  let seed = "(seed : \{bs})"
  let xs = "(xs : \{bs})"
  let p = "(p : \{bs})"
  let w = "(w : \{bs})"
  let z = "(z : \{bs})"
  let q = "(q : Num)"
  let cap = "(cap : Num)"
  let start = "8*LENGTH(\{p})"
  let ip = "APPEND(\{p},APPEND(\{w},\{z}))"
  let spare = "8*LENGTH(\{ip})-\{start}-(k : Num)"
  let args = "∀ seed : \{bs}, ∀ xs : \{bs}, ∀ w : \{bs}, ∀ p : \{bs}, ∀ z : \{bs}, ∀ cap : Num, "
  def("fast_wire","fast_wire(seed,xs,w) == (∀ p : \{bs}, ∀ z : \{bs}, ∃ k : Num, ∃ q : Num, "+
    "k <= 8*LENGTH(w) && DIV(q+7,8) == LENGTH(p)+LENGTH(w) && "+
    "fast_path(k,\{ip},seed,xs,initial_state(\{start}),q))",
    doc="A forward description of a complete member by its encoded fields at any byte-aligned embedding.")
  let _ = lemma("fast_inflate",args+"fast_wire(seed,xs,w) && LENGTH(xs) <= cap → "+
    "(∃ q : Num, inflate_raw_seeded(seed,SOME(cap),32768,\{ip},\{start}) == Ok(xs,q) && DIV(q+7,8) == LENGTH(p)+LENGTH(w))",
    seq([rw([thm("fast_wire")]),gz_strip,
      @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([tm(p),tm(z)]),t))),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.exists_tac(tm(q)),
      @tactics.mp_tac(at("fast_walk",["(k : Num)",ip,seed,xs,"initial_state(\{start})",q,cap,spare])),
      have("(k : Num)+(\{spare}) == 8*LENGTH(\{ip})-\{start}",seq([rw([l("LENGTH_APPEND")]),@int.asm_arith_tac])),
      arw([thm("inflate_raw_seeded"),arith("∀ n : Num, 1+n == SUC(n)")])]),kind="theorem")
  let _ = lemma("fast_finish",args+"fast_wire(seed,xs,w) && LENGTH(xs) <= cap → "+
    "finish_flate(inflate_raw_seeded(seed,SOME(cap),32768,\{ip},\{start})) == Ok(xs,LENGTH(p)+LENGTH(w))",
    seq([gz_strip,fixed_fact("fast_inflate",[seed,xs,w,p,z,cap],arw([])),arw([thm("finish_flate")])]))
}

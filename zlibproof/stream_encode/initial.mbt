// A byte-level reference image for initialization, including the
// untouched parts of a reused or poisoned state. Format and mode are
// interpreted as unsigned words. Absence is distinct from SOME(NIL).

///|
fn initial_rules() -> Unit raise {
  let l = @lists.thm
  let state = "(state : \{bs})"
  let d = "(d : Option[\{bs}])"
  let f = "(f : Num)"
  let m = "(m : Num)"
  let vars = "∀ state : \{bs}, ∀ f : Num, ∀ m : Num, ∀ d : Option[\{bs}], "
  let n = "LENGTH(\{state})"
  let zero = (n : Int)=>"REPLICATE(\{n},(word(0) : Word[8]))"
  def("se_required","se_required(\{m}) == (if m == 1 { 295264 } else if m == 2 { 459104 } else { 98656 })")
  def("se_header","se_header(\{f},\{d}) == (if f == 0 { NIL } else if f == 1 { store_zhead(d) } else { store_ghead })")
  def("se_history","se_history(\{d}) == drop(LENGTH(fast_seed(d))-32768,fast_seed(d))")
  def("se_put","se_put(\{state},i,(xs : \{bs})) == APPEND(take(i,state),APPEND(xs,drop(i+LENGTH(xs),state)))")
  let _ = lemma("se_put_extent","∀ state : \{bs}, ∀ i : Num, ∀ xs : \{bs}, "+
    "i+LENGTH(xs) <= LENGTH(state) → LENGTH(se_put(state,i,xs)) == LENGTH(state)",
    seq([strip,have("(i : Num) <= \{n}",@int.asm_arith_tac),
      @simp.asm_simp_tac(ths([thm("se_put"),l("LENGTH_APPEND"),thm("length_take"),thm("length_drop")])),
      @int.asm_arith_tac]))
  let _ = lemma("se_head_limit","∀ f : Num, ∀ d : Option[\{bs}], LENGTH(se_header(f,d)) <= 10",
    seq([gen,@tactics.struct_cases_tac(@bool.ispec(tm(d),@ind_types.cases("option"))),
      rw(["se_header","store_zhead","store_ghead","store_be32"].map(thm)),
      @tactics.repeat_tac(@class.cond_cases_tac),rw([l("LENGTH")]),@int.arith_tac]))
  let _ = lemma("se_hist_limit","∀ d : Option[\{bs}], LENGTH(se_history(d)) <= 32768",
    seq([rw([thm("se_history"),thm("length_drop")]),@int.arith_tac]))
  let fields = ["0","0","if f == 1 && !(d == NONE) { adler32(fast_seed(d)) } else { 0 }",
    "1","if d == NONE { 0 } else { 1 }","0","f","m","0","if f == 1 { 1 } else { 0 }",
    "0","32768","0","0","LENGTH(se_history(d))","0","0","LENGTH(se_header(f,d))"]
  let head = fields.rev_fold(init=zero(184),(rest,v)=>"APPEND(serialise_i32(word(\{v})),\{rest})")
  def("se_initial_header","se_initial_header(\{f},\{m},\{d}) == \{head}")
  let _ = lemma("se_initial_header_length","∀ f : Num, ∀ m : Num, ∀ d : Option[\{bs}], LENGTH(se_initial_header(f,m,d)) == 256",
    seq([rw([thm("se_initial_header"),l("LENGTH_APPEND"),l("LENGTH_REPLICATE"),thm("serialise_i32_length")]),@int.arith_tac]))
  let hist = "se_history(\{d})"
  let hdr = "se_header(\{f},\{d})"
  let work = "se_put(\{state},98592,\{zero(24)})"
  let window = "se_put(\{work},33024-LENGTH(\{hist}),\{hist})"
  let body = "se_put(\{window},65792,\{hdr})"
  def("se_initial","se_initial(\{state},\{f},\{m},\{d}) == se_put(\{body},0,se_initial_header(f,m,d))")
  let put = (a : String,i : String,b : String)=>seq([
    @tactics.mp_tac(at("se_put_extent",[a,i,b])),
    @tactics.thenl(@tactics.ants_tac,@list.List([
      seq([arw([l("LENGTH_REPLICATE"),thm("se_initial_header_length")]),@int.asm_arith_tac]),
      @tactics.disch_tac,
    ]))])
  let _ = lemma("se_initial_extent",vars+"98656 <= LENGTH(state) → LENGTH(se_initial(state,f,m,d)) == LENGTH(state)",
    seq([strip,@tactics.assume_tac(at("se_head_limit",[f,d])),@tactics.assume_tac(at("se_hist_limit",[d])),
      put(state,"98592",zero(24)),put(work,"33024-LENGTH(\{hist})",hist),put(window,"65792",hdr),
      put(body,"0","se_initial_header(\{f},\{m},\{d})"),arw([thm("se_initial")])]),kind="theorem")
  let small = "((word(4294967288) : Word[32]),state)"
  let invalid = "((word(4294967295) : Word[32]),state)"
  let bad = "2 < f || 2 < m || (f == 2 && !(d == NONE))"
  let ok = "((word(0) : Word[32]),se_initial(state,f,m,d))"
  def("se_init","se_init(\{state},\{f},\{m},\{d}) == (if LENGTH(state) < 98656 { \{small} } "+
    "else if \{bad} { \{invalid} } else if LENGTH(state) < se_required(m) { \{small} } else { \{ok} })")
  let _ = lemma("se_init_reference",vars+"LENGTH(SND(se_init(state,f,m,d))) == LENGTH(state) && "+
    "(if LENGTH(state) < 98656 { se_init(state,f,m,d) == \{small} } "+
    "else if \{bad} { se_init(state,f,m,d) == \{invalid} } "+
    "else if LENGTH(state) < se_required(m) { se_init(state,f,m,d) == \{small} } "+
    "else { se_init(state,f,m,d) == \{ok} && LENGTH(se_header(f,d)) <= 10 && LENGTH(se_history(d)) <= 32768 })",
    seq([gen,rw([thm("se_init")]),@tactics.repeat_tac(seq([@class.cond_cases_tac,arw([@pair.thm("SND")])])),
      @tactics.mp_tac(at("se_initial_extent",[state,f,m,d])),rw([thm("se_head_limit"),thm("se_hist_limit")]),@int.asm_arith_tac]),kind="theorem")
}

// The representation only observes live scratch. During a dynamic
// header the staging array contains a prefix of the concatenated widths.
// Once that prefix is complete both canonical tables become live.

///|
let sd_ns = "List[Num]"

///|
fn sd_layout() -> Unit raise {
  let state = "(state : \{bs})"
  let base = "(base : Num)"
  let lens = "(lens : \{sd_ns})"
  let seed = "(seed : \{bs})"
  let out = "(out : \{bs})"
  let i = "(i : Num)"
  let d = "(d : Num)"
  let hist = "APPEND(REVERSE(out),REVERSE(seed))"
  def("sd_ring", "sd_ring(\{state},\{i}) == EL(8192+i,state)")
  def(
    "sd_history",
    "sd_history(\{state},\{seed},\{out}) == " +
    "(sd_at(state,56) == ring_len(LENGTH(\{hist})) && " +
    "ring_tracks(sd_ring(state),sd_at(state,60),\{hist}))",
  )
  let args = "∀ state : \{bs}, ∀ seed : \{bs}, ∀ out : \{bs}, "
  let _ = lemma(
    "sd_history_exact",
    args +
    "sd_history(state,seed,out) → " +
    "ring_history(sd_ring(state),sd_at(state,60),sd_at(state,56)) == take(sd_at(state,56),\{hist})",
    seq([
      rw([thm("sd_history")]),
      strip,
      arw([]),
      @tactics.match_mp_tac(thm("ring_history_exact")),
      arw([]),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "sd_history_read",
    args +
    "∀ d : Num, sd_history(state,seed,out) && 1 <= d && d <= sd_at(state,56) → " +
    "ring_read(sd_ring(state),sd_at(state,60),d) == EL(d-1,\{hist})",
    seq([
      rw([thm("sd_history"), thm("ring_len")]),
      gen,
      @class.cond_cases_tac,
      strip,
      @tactics.match_mp_tac(thm("ring_read_history")),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          @tactics.first_assum(t => @tactics.accept_tac(t)),
          @int.asm_arith_tac,
        ]),
      ),
    ]),
    kind="theorem",
  )
  def(
    "sd_widths",
    "sd_widths(\{state},\{base},\{lens}) == (∀ i : Num, i < LENGTH(lens) → zbyte(state,base+i) == EL(i,lens))",
  )
  def(
    "sd_rank_start",
    "sd_rank_start(\{lens},\{d}) == LENGTH(FILTER((w : Num) => 0 < w && w < d,lens))",
  )
  def(
    "sd_search_limit",
    "sd_search_limit(\{lens},(limit : Num)) == " +
    "(if sd_rank_start(lens,limit+1) <= 1 { sd_rank_start(lens,limit+1) } else { limit })",
  )
  let rank = "sd_rank_start(lens,d)"
  let symbol = "le_bits(state,8*(base+192+2*(\{rank}+k)),16)"
  def(
    "sd_canonical",
    "sd_canonical(\{state},\{base},\{lens},(limit : Num)) == " +
    "(sd_at(state,base) == sd_search_limit(lens,limit) && " +
    "(∀ d : Num, 1 <= d && d <= limit → " +
    "sd_at(state,base+4*d) == count(lens,d) && " +
    "sd_at(state,base+64+4*d) == first(lens,d) && " +
    "sd_at(state,base+128+4*d) == \{rank} && " +
    "(∀ k : Num, k < count(lens,d) → \{symbol} == symbol_at(lens,d,k,0))))",
    doc="The count, first code and starting rank at each depth determine every reachable u16 symbol. Row zero holds the search depth, even for empty and singleton alphabets.",
  )
  def(
    "sd_alphabets",
    "sd_alphabets(\{state},(ll : \{sd_ns}),(dd : \{sd_ns})) == " +
    "(LENGTH(ll) <= 288 && LENGTH(dd) <= 32 && valid_litlen_tree(ll) && valid_distance_tree(dd) && " +
    "sd_widths(state,256,APPEND(ll,dd)) && sd_canonical(state,4096,ll,15) && sd_canonical(state,5120,dd,15))",
  )
  let _ = lemma(
    "sd_table_ranges",
    "∀ d : Num, ∀ k : Num, 1 <= d && d <= 15 && k < 288 → " +
    "4 <= 4*d && 4*d+4 <= 64 && 64+4*d+4 <= 128 && 128+4*d+4 <= 192 && " +
    "192+2*k+2 <= 768 && 640+768 <= 4096 && 4096+768 <= 5120 && 5120+768 <= 8192",
    @int.arith_tac,
  )
  let _ = lemma(
    "sd_state_ranges",
    "∀ p : Word[32], ∀ state : \{bs}, ∀ i : Num, " +
    "40960 <= LENGTH(state) && \{sd_allocation("p","state")} && i < 32768 → " +
    "val(p)-4+4 == val(p) && val(p)+256+320 <= val(p)+576 && val(p)+576+19 <= val(p)+640 && " +
    "val(p)+8192+i < val(p)+LENGTH(state) && val(p)+8192+i < 4294967296",
    @int.arith_tac,
  )
}

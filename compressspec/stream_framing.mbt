// The wire witness covers the body only. It describes the decoder path
// through each field, without mentioning the decoder result. The budget
// is indexed by block prices, independently of the output schedule.

///|
let stream_format_vars = "∀ f : Num, ∀ m : Num, ∀ d : Option[\{bs}], "

///|
fn stream_frame_rules() -> Unit raise {
  let l = @lists.thm
  let x = "(xs : \{bs})"
  let w = "(w : \{bs})"
  let d = "(d : Option[\{bs}])"
  let f = "(f : Num)"
  let m = "(m : Num)"
  let seed = "(seed : \{bs})"
  let pay = "stream_payload(m,stream_seed(f,d),xs,w)"
  let framed = "stream_frame(f,d,xs,w)"
  let space = "deflate_bound(LENGTH(xs),stream_overhead(f,d))"
  let basic = "∀ xs : \{bs}, ∀ w : \{bs}, "
  def("stream_seed","stream_seed(\{f},d) == (if f == 2 { NIL } else { fast_seed(d) })")
  def("stream_frame","stream_frame(\{f},d,xs,\{w}) == (if f == 0 { w } else if f == 1 { fast_zlib(d,xs,w) } else { fast_gzip(xs,w) })")
  def("stream_overhead","stream_overhead(\{f},\{d}) == (if f == 0 { 0 } else if f == 1 { if d == NONE { 6 } else { 10 } } else { 18 })")
  def("stream_payload","stream_payload(\{m},\{seed},xs,w) == (w == spec_store_blocks(xs) || "+
    "(((m == 1 && fast_wire(seed,xs,w)) || (m == 2 && standard_wire(seed,xs,w))) && "+
    "(∃ prices : \{sched_ty}, LENGTH(w) <= fast_budget(store_extra(LENGTH(xs)),LENGTH(xs),prices,0,0))))")
  let _ = lemma("stream_payload_bound","∀ m : Num, ∀ seed : \{bs}, "+basic+
    "stream_payload(m,seed,xs,w) → LENGTH(w) <= deflate_bound(LENGTH(xs),0)",
    @tactics.thenl(seq([rw([thm("stream_payload")]),gz_strip]),@list.List([
      seq([arw([thm("store_blocks_length"),thm("store_bound_extra")]),@int.arith_tac]),
      ..Array::make(2,seq([@tactics.mp_tac(at("fast_deflate_bound",["LENGTH(\{x})","(prices : \{sched_ty})","0","0"])),
        rw([@arith.thm("ADD_CLAUSES")]),@int.asm_arith_tac])),
    ])))
  let fcases = seq([@class.asm_cases_tac(tm("\{f} == 0")),
    @tactics.try_tac(@logic.solve(@int.asm_arith_tac))])
  let frame_defs = ["stream_frame","stream_overhead","fast_zlib","fast_gzip","store_ghead","store_zhead",
     "store_be32","store_gtail","serialise_i32_length","store_bound_extra"].map(thm)+
    [l("LENGTH_APPEND"),l("LENGTH"),@ind_types.thm("option_DISTINCT"),@equal.gsym(@ind_types.thm("option_DISTINCT"))]
  let _ = lemma("stream_frame_bound",stream_format_vars+basic+pay+" → LENGTH(\{framed}) <= \{space}",
    seq([gz_strip,fixed_fact("stream_payload_bound",[m,"stream_seed(\{f},\{d})",x,w],arw([])),
      @tactics.struct_cases_tac(@bool.ispec(tm(d),@ind_types.cases("option"))),
      @tactics.pop_assum(t=>@tactics.mp_tac(t)),rw(frame_defs),gz_split(frame_defs),@int.asm_arith_tac]))
  let more = "(∀ z : \{bs}, ∀ limit : Num, LENGTH(xs) <= limit → "
  let terms = [
    ("raw","seed","w","spec_flate_dict_into(seed,"),
    ("zlib","fast_seed(d)","fast_zlib(d,xs,w)","spec_zlib_dict_into(d,"),
    ("gzip","NIL","fast_gzip(xs,w)","spec_gzip_member_into("),
  ]
  for (tag,hist,wire,decoder) in terms {
    let vars = match tag {
      "raw" => "∀ seed : \{bs}, "
      "zlib" => "∀ d : Option[\{bs}], "
      _ => ""
    }
    let store = thm("deflate_store_"+tag+"_inverse")
    let expand = ["spec_deflate_raw_store","spec_zlib_deflate_store","spec_gzip_deflate_store","fast_zlib","fast_gzip"].map(thm)
    let _ = lemma("stream_"+tag+"_inverse",vars+"∀ m : Num, "+basic+"stream_payload(m,\{hist},xs,w) → "+
      more+decoder+"APPEND(\{wire},z),limit) == Ok(xs,LENGTH(\{wire})))",
      @tactics.thenl(seq([rw([thm("stream_payload")]),gz_strip]),@list.List([
        seq([arw(expand),@tactics.match_mp_tac(@simp.rewrite_rule(ths(expand))(store)),arw([])]),
        seq([@tactics.match_mp_tac(thm("deflate_fast_"+tag+"_inverse")),arw([])]),
        seq([@tactics.match_mp_tac(thm("deflate_standard_"+tag+"_inverse")),arw([])]),
      ])),kind="theorem")
  }
  let decode = (wire : String)=>{
    let tail = "APPEND(\{wire},z),limit)"
    "(if f == 0 { spec_flate_dict_into(fast_seed(d),\{tail} } else if f == 1 { "+
      "spec_zlib_dict_into(d,\{tail} } else { spec_gzip_member_into(\{tail} }) == Ok(xs,LENGTH(\{wire}))"
  }
  let _ = lemma("stream_frame_inverse",stream_format_vars+basic+"f <= 2 && \{pay} → "+more+decode(framed)+")",
    seq([gz_strip,fcases,@class.asm_cases_tac(tm("\{f} == 1")),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @class.asm_cases_tac(tm("\{f} == 2")),@tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.undisch_tac(tm("stream_payload(\{m},stream_seed(\{f},\{d}),\{x},\{w})")),
      arw([thm("stream_frame"),thm("stream_seed")]),store_calc,rw([]),@tactics.disch_tac,
      @tactics.first(@list.List(terms.map(t=>{
        let args = match t.0 { "raw" => ["fast_seed(\{d})"]; "zlib" => [d]; _ => [] }
        @logic.solve(seq([@tactics.mp_tac(at("stream_"+t.0+"_inverse",args+[m,x,w])),
          arw([]),@tactics.disch_then(th=>@tactics.match_mp_tac(th)),arw([])]))
      })))]),kind="theorem")
}

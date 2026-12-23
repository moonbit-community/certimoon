// A valid output describes its source bytes in forward order. Intermediate
// commands must stay within the bit and source bounds of this particular
// member. The last command ends the member without consuming the suffix.

///|
fn standard_walk_rules() -> Unit raise {
  let l = @lists.thm
  let ip = "(input : \{bs})"
  let seed = "(seed : \{bs})"
  let xs = "(xs : \{bs})"
  let s = "(s : ZState)"
  let cap = "(cap : Num)"
  let args = "∀ input : \{bs}, ∀ seed : \{bs}, ∀ xs : \{bs}, ∀ s : ZState, "
  let endstate = "ZState(q,REVERSE(xs),Header)"
  def("standard_range","standard_range(input,seed,\{xs},s,stop,t) == (standard_emit(input,seed,s,stop,t) && "+
    "cursor(s) < cursor(t) && cursor(t) <= 8*LENGTH(input) && produced(s) <= produced(t) && produced(t) <= LENGTH(xs))")
  let _ = lemma("standard_commit",args+"∀ stop : Bool, ∀ t : ZState, ∀ cap : Num, "+
    "standard_range(input,seed,xs,s,stop,t) && LENGTH(xs) <= cap → "+
    "seed_step(seed,SOME(cap),32768,input,s) == (if stop { Halt(Ok(REVERSE(history(t)),cursor(t))) } else { Next(t) })",
    seq([rw([thm("standard_range")]),gz_strip,
      have("produced((t : ZState)) <= \{cap}",@int.asm_arith_tac),
      rw([thm("seed_step")]),store_simp([thm("standard_emit_inverse")]),
      arw([@pair.thm("FST"),@pair.thm("SND"),thm("commit_command"),thm("advances"),thm("within_limit")])]))
  prim("standard_path","standard_path(0,input,seed,xs,s,q) == standard_range(input,seed,xs,s,true,\{endstate}) && "+
    "standard_path(SUC(k),input,seed,xs,s,q) == (∃ t : ZState, standard_range(input,seed,xs,s,false,t) && standard_path(k,input,seed,xs,t,q))")
  let _ = lemma("standard_walk","∀ k : Num, "+args+"∀ q : Num, ∀ cap : Num, ∀ r : Num, "+
    "standard_path(k,input,seed,xs,s,q) && LENGTH(xs) <= cap → "+
    "seed_walk(SUC(k+r),seed,SOME(cap),32768,input,s) == Ok(xs,q)",
    @tactics.thenl(seq([@nums.induct_tac,rw([thm("standard_path"),@arith.thm("ADD_CLAUSES")]),gz_strip,
      @simp.once_rewrite_tac(ths([thm("seed_walk")])),
    ]),@list.List([
        seq([fixed_fact("standard_commit",[ip,seed,xs,s,"true","ZState((q : Num),REVERSE(\{xs}),Header)",cap],arw([])),
          arw([thm("resume_walk"),thm("history"),thm("cursor"),l("REVERSE_REVERSE")])]),
        seq([fixed_fact("standard_commit",[ip,seed,xs,s,"false","(t : ZState)",cap],arw([])),
          arw([thm("resume_walk")]),store_simp([])]),
      ])),kind="theorem")
}

///|
fn standard_inflate_rules() -> Unit raise {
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
  def("standard_wire","standard_wire(seed,xs,w) == (∀ p : \{bs}, ∀ z : \{bs}, ∃ k : Num, ∃ q : Num, "+
    "k <= 8*LENGTH(w) && DIV(q+7,8) == LENGTH(p)+LENGTH(w) && "+
    "standard_path(k,\{ip},seed,xs,initial_state(\{start}),q))",
    doc="A forward description of a complete member by its encoded fields at any byte-aligned embedding.")
  let _ = lemma("standard_inflate",args+"standard_wire(seed,xs,w) && LENGTH(xs) <= cap → "+
    "(∃ q : Num, inflate_raw_seeded(seed,SOME(cap),32768,\{ip},\{start}) == Ok(xs,q) && DIV(q+7,8) == LENGTH(p)+LENGTH(w))",
    seq([rw([thm("standard_wire")]),gz_strip,
      @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([tm(p),tm(z)]),t))),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.exists_tac(tm(q)),
      @tactics.mp_tac(at("standard_walk",["(k : Num)",ip,seed,xs,"initial_state(\{start})",q,cap,spare])),
      have("(k : Num)+(\{spare}) == 8*LENGTH(\{ip})-\{start}",seq([rw([l("LENGTH_APPEND")]),@int.asm_arith_tac])),
      arw([thm("inflate_raw_seeded"),arith("∀ n : Num, 1+n == SUC(n)")])]),kind="theorem")
  let _ = lemma("standard_finish",args+"standard_wire(seed,xs,w) && LENGTH(xs) <= cap → "+
    "finish_flate(inflate_raw_seeded(seed,SOME(cap),32768,\{ip},\{start})) == Ok(xs,LENGTH(p)+LENGTH(w))",
    seq([gz_strip,fixed_fact("standard_inflate",[seed,xs,w,p,z,cap],arw([])),arw([thm("finish_flate")])]))
}

///|
fn standard_framing_rules() -> Unit raise {
  let l = @lists.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let xs = "(xs : \{bs})"
  let z = "(z : \{bs})"
  let w = "(w : \{bs})"
  let cap = "(cap : Num)"
  let empty = "(NIL : \{bs})"
  let vars = "∀ xs : \{bs}, ∀ w : \{bs}, ∀ z : \{bs}, ∀ cap : Num, "
  let enough = (seed : String)=>"standard_wire(\{seed},xs,w) && LENGTH(xs) <= cap → "
  let args = "APPEND(w,z),cap) == Ok(xs,LENGTH(w))"
  let _ = lemma("deflate_standard_raw_inverse","∀ seed : \{bs}, "+vars+enough("seed")+"spec_flate_dict_into(seed,"+args,
    seq([gz_strip,@tactics.mp_tac(at("standard_finish",["(seed : \{bs})",xs,w,empty,z,cap])),
      arw([thm("spec_flate_dict_into"),l("LENGTH"),l("APPEND"),@arith.thm("ADD_CLAUSES"),@arith.thm("MULT_CLAUSES")])]),
    kind="theorem")
  let _ = lemma("deflate_standard_flate_inverse",vars+enough("NIL")+"spec_flate_into("+args,
    seq([gz_strip,rw([@equal.gsym(thm("spec_flate_dict_empty"))]),@tactics.match_mp_tac(thm("deflate_standard_raw_inverse")),arw([])]),
    kind="theorem")
  let dict_args = (d : String) => {
    let e = "fast_zlib(\{d},xs,w)"
    "spec_zlib_dict_into(\{d},APPEND(\{e},z),cap) == Ok(xs,LENGTH(\{e}))"
  }
  for (tag,h,d) in [("plain",2,"NONE"),("preset",6,"SOME((d : \{bs}))"),("gzip",10,"NONE")] {
    let gzip = h == 10
    let seed = if h == 6 { "(d : \{bs})" } else { empty }
    let stmt = if gzip {
      vars+enough(seed)+"spec_gzip_member_into(APPEND(fast_gzip(xs,w),z),cap) == Ok(xs,LENGTH(fast_gzip(xs,w)))"
    } else { (if h == 6 { "∀ d : \{bs}, " } else { "" })+vars+enough(seed)+dict_args(d) }
    let head = if gzip { "store_ghead" } else { "store_zhead(\{d})" }
    let rest = if gzip { "store_gtail(\{xs})" } else { "store_be32(adler32(\{xs}))" }
    let header = thm(if gzip { "store_gheader" } else { "store_zhead_\{h}" })
    let run = at("standard_finish",[seed,xs,w,head,"APPEND(\{rest},\{z})",cap])
    let checker = at(if gzip { "store_crc_frame" } else { "store_check_adler" },["APPEND(\{head},\{w})",xs,z])
    let bounds = [arith("8*2 == 16 && 8*6 == 48 && 8*10 == 80"),app,l("LENGTH_APPEND"),header,
      thm("store_be32_length"),thm("store_gtail_length"),thm("inflate_raw_seeded_empty")]
    let defs = ["fast_zlib","fast_gzip","spec_zlib_dict_into","dict_request","dict_payload","finish_dict",
      "check_dict_trailer","store_dictid","spec_gzip_member_into","gzip_member_at","gzip_body","gzip_finish"].map(thm)
    let name = if gzip { "deflate_standard_gzip_inverse" } else { "standard_zlib_"+tag }
    let _ = lemma(name,stmt,seq([gz_strip,
      @tactics.mp_tac(run),arw(bounds),
      @tactics.disch_then(t=>rw(defs+bounds+[t,@simp.rewrite_rule(ths(bounds))(checker),
        arith("∀ i : Num, ∀ z : Num, !(6+(i+(4+z)) < 6)")])),
      gz_split([]),@tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.ap_term_tac,@int.asm_arith_tac]),kind=if gzip {"theorem"} else {"lemma"})
  }
  let _ = lemma("deflate_standard_zlib_inverse","∀ d : Option[\{bs}], "+vars+enough("fast_seed(d)")+dict_args("d"),
    seq([gz_gen,@tactics.struct_cases_tac(@bool.ispec(tm("(d : Option[\{bs}])"),@ind_types.cases("option"))),
      rw([thm("fast_seed")]),gz_strip,store_simp([thm("standard_zlib_plain"),thm("standard_zlib_preset")])]),kind="theorem")
}

///|
fn fixed_framing_rules() -> Unit raise {
  let l = @lists.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let xs = "(xs : \{bs})"
  let z = "(z : \{bs})"
  let w = "(w : \{bs})"
  let cap = "(cap : Num)"
  let empty = "(NIL : \{bs})"
  let vars = "∀ xs : \{bs}, ∀ w : \{bs}, ∀ z : \{bs}, ∀ cap : Num, "
  let enough = (seed : String)=>"fast_wire(\{seed},xs,w) && LENGTH(xs) <= cap → "
  let args = "APPEND(w,z),cap) == Ok(xs,LENGTH(w))"
  let _ = lemma("deflate_fast_raw_inverse","∀ seed : \{bs}, "+vars+enough("seed")+"spec_flate_dict_into(seed,"+args,
    seq([gz_strip,@tactics.mp_tac(at("fast_finish",["(seed : \{bs})",xs,w,empty,z,cap])),
      arw([thm("spec_flate_dict_into"),l("LENGTH"),l("APPEND"),@arith.thm("ADD_CLAUSES"),@arith.thm("MULT_CLAUSES")])]),
    kind="theorem")
  let _ = lemma("deflate_fast_flate_inverse",vars+enough("NIL")+"spec_flate_into("+args,
    seq([gz_strip,rw([@equal.gsym(thm("spec_flate_dict_empty"))]),@tactics.match_mp_tac(thm("deflate_fast_raw_inverse")),arw([])]),
    kind="theorem")
  prim("fast_seed","fast_seed((NONE : Option[\{bs}])) == NIL && fast_seed(SOME(d)) == d",on="option")
  def("fast_zlib","fast_zlib(d,xs,w) == APPEND(store_zhead(d),APPEND(w,store_be32(adler32(xs))))")
  def("fast_gzip","fast_gzip(xs,w) == APPEND(store_ghead,APPEND(w,store_gtail(xs)))")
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
    let run = at("fast_finish",[seed,xs,w,head,"APPEND(\{rest},\{z})",cap])
    let checker = at(if gzip { "store_crc_frame" } else { "store_check_adler" },["APPEND(\{head},\{w})",xs,z])
    let bounds = [arith("8*2 == 16 && 8*6 == 48 && 8*10 == 80"),app,l("LENGTH_APPEND"),header,
      thm("store_be32_length"),thm("store_gtail_length"),thm("inflate_raw_seeded_empty")]
    let defs = ["fast_zlib","fast_gzip","spec_zlib_dict_into","dict_request","dict_payload","finish_dict",
      "check_dict_trailer","store_dictid","spec_gzip_member_into","gzip_member_at","gzip_body","gzip_finish"].map(thm)
    let name = if gzip { "deflate_fast_gzip_inverse" } else { "fast_zlib_"+tag }
    let _ = lemma(name,stmt,seq([gz_strip,
      @tactics.mp_tac(run),arw(bounds),
      @tactics.disch_then(t=>rw(defs+bounds+[t,@simp.rewrite_rule(ths(bounds))(checker),
        arith("∀ i : Num, ∀ z : Num, !(6+(i+(4+z)) < 6)")])),
      gz_split([]),@tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.ap_term_tac,@int.asm_arith_tac]),kind=if gzip {"theorem"} else {"lemma"})
  }
  let _ = lemma("deflate_fast_zlib_inverse","∀ d : Option[\{bs}], "+vars+enough("fast_seed(d)")+dict_args("d"),
    seq([gz_gen,@tactics.struct_cases_tac(@bool.ispec(tm("(d : Option[\{bs}])"),@ind_types.cases("option"))),
      rw([thm("fast_seed")]),gz_strip,store_simp([thm("fast_zlib_plain"),thm("fast_zlib_preset")])]),kind="theorem")
}

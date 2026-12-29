///|
fn store_framing_fields() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let val8 = [@words.thm("VAL_WORD"),@words.thm("DIMINDEX_8")]
  let digits = [1,256,65536,16777216].map(n=>
    @tactics.mp_tac(@bool.ispecl(@list.List([tm("DIV((n : Num),\{n})"),tm("256")]),a("DIVISION"))))
  let _ = lemma("store_be32_digits",
    "∀ n : Num, n < 4294967296 → 16777216*MOD(DIV(n,16777216),256)+65536*MOD(DIV(n,65536),256)+256*MOD(DIV(n,256),256)+MOD(n,256) == n",
    seq([gz_strip,have("DIV((n : Num),4294967296) == 0",seq([@tactics.match_mp_tac(a("DIV_LT")),arw([])]))]+
      digits+[rw([a("DIV_DIV"),a("DIV_1")]),store_calc,arw([]),@int.arith_tac]))
  let _ = lemma("store_adler_bound","∀ xs : \{bs}, adler32(xs) < 4294967296",
    seq([gz_gen,@tactics.mp_tac(at("adler_reduced",["(xs : \{bs})","1","0"])),rw([thm("adler32")]),@int.arith_tac]))
  let _ = lemma("store_check_adler",store_lists+
    "adler_trailer(APPEND(p,APPEND(store_be32(adler32(xs)),z)),LENGTH(p)) == adler32(xs)",
    seq([gz_gen,rw([thm("store_be32"),l("APPEND")]),
      rw([thm("adler_trailer"),thm("zbyte"),l("EL_APPEND"),l("EL_CONS"),
        arith("∀ i : Num, !(i < i) && !(i+1 < i) && !(i+2 < i) && !(i+3 < i)"),
        arith("∀ i : Num, i-i == 0 && i+1-i == 1 && i+2-i == 2 && i+3-i == 3")]),
      store_calc,rw(val8),store_calc,rw([]),@tactics.match_mp_tac(thm("store_be32_digits")),rw([thm("store_adler_bound")])]))
  let _ = lemma("store_check_crc",
    "∀ p : \{bs}, ∀ z : \{bs}, ∀ x : Word[32], gzip_le32(APPEND(p,APPEND(serialise_i32(x),z)),LENGTH(p)) == x",
    seq([gz_gen,rw([thm("gzip_le32"),thm("store_slice")]),
      @tactics.mp_tac(at("store_slice",["serialise_i32((x : Word[32]))","(z : \{bs})"])),
      rw([thm("serialise_i32_length")]),@tactics.disch_then(t=>rw([t,thm("deserialise_serialise_i32")]))]))
  let _ = lemma("store_crc_frame",store_lists+
    "gzip_trailer(APPEND(p,APPEND(store_gtail(xs),z)),xs,LENGTH(p)) == Ok(xs,LENGTH(p)+8)",
    seq([gz_gen,rw([thm("gzip_trailer"),thm("store_gtail"),app,thm("store_check_crc"),
        l("LENGTH_APPEND"),thm("serialise_i32_length"),
        arith("∀ p : Num, ∀ z : Num, p+8 <= p+(4+4+z)")]),
      @tactics.mp_tac(at("store_check_crc",["APPEND((p : \{bs}),serialise_i32(crc32((xs : \{bs}))))",
        "(z : \{bs})","(word(LENGTH((xs : \{bs}))) : Word[32])"])),
      rw([app,l("LENGTH_APPEND"),thm("serialise_i32_length")]),@tactics.disch_then(t=>rw([t]))]))
  let head_simp = seq([rw([thm("zbyte"),l("APPEND"),l("EL_CONS"),l("LENGTH"),a("ADD_CLAUSES")]),
    store_calc,rw(val8),store_calc,rw([]),store_calc,rw([])])
  for (d,n) in [("NONE",2),("SOME(d)",6)] {
    let v = if n == 6 { "∀ d : \{bs}, " } else { "" }
    let x = "APPEND(store_zhead(\{d}),z)"
    let flag = if n == 6 { "" } else { "!" }
    let _ = lemma("store_zhead_\{n}",v+"∀ z : \{bs}, LENGTH(store_zhead(\{d})) == \{n} && "+
      "zheader_valid(\{x}) && zwindow(\{x}) == 32768 && \{flag}has_dictionary(\{x})",
      seq([gz_gen,rw([thm("zheader_valid"),thm("zwindow"),thm("has_dictionary"),thm("store_zhead"),
        thm("store_be32")]),head_simp,@int.arith_tac]))
  }
  let _ = lemma("store_dictid","∀ d : \{bs}, ∀ z : \{bs}, adler_trailer(APPEND(store_zhead(SOME(d)),z),2) == adler32(d)",
    seq([gz_gen,@tactics.mp_tac(at("store_check_adler",["([word(120),word(32)] : \{bs})","(d : \{bs})","(z : \{bs})"])),
      rw([thm("store_zhead"),l("APPEND"),l("LENGTH")]),store_calc,rw([])]))
  let _ = lemma("store_gheader","∀ z : \{bs}, LENGTH(store_ghead) == 10 && gzip_parse_header(APPEND(store_ghead,z),0) == Ok(NIL,10)",
    seq([gz_gen,rw(["gzip_parse_header","gzip_checked","gzip_count","gzip_comment","gzip_name",
      "gzip_string","gzip_fixed","gzip_flag","store_ghead"].map(thm)),head_simp,
      @tactics.conv_tac(@words.word_reduce_conv),rw([]),
      gz_split([]),@int.asm_arith_tac]))
}

///|
fn store_framing_inverse() -> Unit raise {
  let l = @lists.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let xs = "(xs : \{bs})"
  let z = "(z : \{bs})"
  let cap = "(cap : Num)"
  let vars = "∀ xs : \{bs}, ∀ z : \{bs}, "
  let enough = "∀ cap : Num, LENGTH(xs) <= cap → "
  let dict_args = (d : String) => {
    let e = "spec_zlib_deflate_store(\{d},xs)"
    "spec_zlib_dict_into(\{d},APPEND(\{e},z),cap) == Ok(xs,LENGTH(\{e}))"
  }
  let _ = lemma("store_be32_length","∀ n : Num, LENGTH(store_be32(n)) == 4",
    seq([rw([thm("store_be32"),l("LENGTH")]),store_calc]))
  let _ = lemma("store_gtail_length","∀ xs : \{bs}, LENGTH(store_gtail(xs)) == 8",
    seq([rw([thm("store_gtail"),l("LENGTH_APPEND"),thm("serialise_i32_length")]),store_calc]))
  for (tag,h,d) in [("plain",2,"NONE"),("preset",6,"SOME((d : \{bs}))"),("prefix",2,"NONE"),("gzip",10,"NONE")] {
    let gzip = h == 10
    let prefix = tag == "prefix"
    let e = if gzip { "spec_gzip_deflate_store(xs)" } else { "spec_zlib_deflate_store(NONE,xs)" }
    let stmt = if gzip {
      vars+enough+"spec_gzip_member_into(APPEND(\{e},z),cap) == Ok(xs,LENGTH(\{e}))"
    } else if prefix {
      vars+"spec_decode_prefix(APPEND(\{e},z)) == Ok(xs,LENGTH(\{e}))"
    } else { (if h == 6 { "∀ d : \{bs}, " } else { "" })+vars+enough+dict_args(d) }
    let head = if gzip { "store_ghead" } else { "store_zhead(\{d})" }
    let rest = if gzip { "store_gtail(\{xs})" } else { "store_be32(adler32(\{xs}))" }
    let seed = if h == 6 { "(d : \{bs})" } else { "(NIL : \{bs})" }
    let lim = if prefix { "(NONE : Option[Num])" } else { "SOME(\{cap})" }
    let header = thm(if gzip { "store_gheader" } else { "store_zhead_\{h}" })
    let run = at("store_inflate",[head,xs,"APPEND(\{rest},\{z})",seed,lim,"32768"])
    let checker = at(if gzip { "store_crc_frame" } else { "store_check_adler" },
      ["APPEND(\{head},spec_store_blocks(\{xs}))",xs,z])
    let bounds = [arith("8*2 == 16 && 8*6 == 48 && 8*10 == 80"),app,l("LENGTH_APPEND"),header,thm("store_be32_length"),thm("store_gtail_length"),thm("store_div8"),
      thm("inflate_raw_seeded_empty"),thm("within_limit")]
    let defs = ["spec_zlib_deflate_store","spec_gzip_deflate_store","spec_decode_prefix","decode","spec_zlib_dict_into",
      "dict_request","dict_payload","finish_dict","check_dict_trailer","finish_member","check_trailer","store_dictid",
      "finish_flate","spec_gzip_member_into","gzip_member_at","gzip_body","gzip_finish"].map(thm)
    let name = if prefix || gzip { "deflate_store_"+tag+"_inverse" } else { "store_zlib_"+tag }
    let _ = lemma(name,stmt,seq([gz_strip,
      @tactics.mp_tac(run),arw(bounds),
      @tactics.disch_then(t=>rw(defs+bounds+[t,@simp.rewrite_rule(ths(bounds))(checker),
        arith("∀ i : Num, ∀ z : Num, !(6+(i+(4+z)) < 6)")])),
      gz_split([]),@tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.ap_term_tac,@int.asm_arith_tac]),
      kind=if prefix || gzip { "theorem" } else { "lemma" })
  }
  let _ = lemma("deflate_store_zlib_inverse","∀ d : Option[\{bs}], "+vars+enough+dict_args("d"),
    seq([gz_gen,@tactics.struct_cases_tac(@bool.ispec(tm("(d : Option[\{bs}])"),@ind_types.cases("option"))),
      @tactics.disch_tac,store_simp([thm("store_zlib_plain"),thm("store_zlib_preset")])]),kind="theorem")
  let _ = lemma("deflate_store_gzip_complete","∀ xs : \{bs}, "+enough+
    "spec_gzip_into(spec_gzip_deflate_store(xs),cap) == Ok(xs,LENGTH(spec_gzip_deflate_store(xs)))",
    seq([gz_strip,@tactics.mp_tac(at("deflate_store_gzip_inverse",[xs,"(NIL : \{bs})",cap])),
      arw([l("APPEND_NIL"),thm("spec_gzip_member_into")]),
      @tactics.disch_then(t=>rw([thm("spec_gzip_into"),thm("gzip_walk"),thm("gzip_join"),t]))]),kind="theorem")
}

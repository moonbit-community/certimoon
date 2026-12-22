///|
let original = "(dict : List[Word[8]])"

///|
let limit = "LENGTH(\{original})"

///|
let whole = "spec_gzip_into(\{source},\{limit})"

///|
let total_status = "(if \{short} { word(4294967292) } else { gret(\{whole}) } : Word[32])"

///|
let negative = "word_ilt(\{range_result},word(0))"

///|
let left = "(fuel : Num)"

///|
let path = "gpath(\{source},\{original},\{prefix_bytes},\{remaining},\{start},\{left},\{short})"

///|
let actual = "APPEND(\{prefix_bytes},\{produced})"

///|
let suffix = "zrest(LENGTH(\{produced}),\{remaining})"

///|
let path_next = "gpath(\{source},\{original},\{actual},\{suffix},\{consumed},\{left}-1,\{short})"

///|
let progress : String = "!\{short} && \{valid} && \{fits} && \{raw_ok} && \{consumed} <= \{source_len} && "+
  "\{member_at} == Ok(\{produced},\{consumed}) && \{range_result} == word(LENGTH(\{produced})) && "+
  "\{start}+19 <= \{consumed} && LENGTH(\{produced}) <= \{cap}"

///|
fn walk_rules() -> Unit raise {
  let p = "∀ input : \{bs}, ∀ origin : Num, ∀ buf : \{bs}, ∀ tab : \{bs}, ∀ nw : Word[32], "
  let facts = "\{source_len} < 2147483648 && \{cap} < 2147483648 && \{active_fits}"
  let simplify = ["raw_observe","gzip_finish","gzip_trailer","gret"].map(thm)
  let _ = lemma("grange_progress",p+"\{facts} → (!\{negative} → (\{progress}))",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @class.asm_cases_tac(tm(short)),
      arw([]),@tactics.conv_tac(@words.word_reduce_conv),rw([]),
      @tactics.thenl(@class.asm_cases_tac(tm(valid)),@list.List([
        seq([have(fits,seq([@tactics.first_assum(@tactics.match_mp_tac),arw([])])),
          get_fact("gsize",[as_word("nw"),table_data],tac=arw([])),
          get_fact("gmember_raw",[source,start,remaining,as_word("nw")],tac=seq([arw([]),@int.asm_arith_tac])),
          have("LENGTH(\{produced}) <= \{cap}",seq([both([thm("zraw_fits")]),@logic.split_conjs(),arw([])])),
          @tactics.mp_tac(at("gzip_member_progress",["SOME(\{cap})",source,start,produced,consumed])),
          arw(simplify),
          @tactics.repeat_tac(seq([@class.cond_cases_tac,arw(simplify),
            @tactics.conv_tac(@words.word_reduce_conv),arw([])])),@int.asm_arith_tac]),
        seq([get_fact("gheader_failure",[source,start,remaining],tac=arw([])),
          arw([@equal.gsym(thm("gvalid"))])]),
      ]))]))
  let cases = @tactics.struct_cases_tac(@bool.spec(tm("(res : DecodeResult)"),@ind_types.cases("decodeResult")))
  let _ = lemma("gprepend_nil","∀ res : DecodeResult, gzip_prepend(res,NIL) == res",
    seq([gen(),cases,rw([thm("gzip_prepend"),@lists.thm("APPEND")])]))
  let _ = lemma("gprepend_assoc","∀ res : DecodeResult, ∀ a : \{bs}, ∀ b : \{bs}, "+
    "gzip_prepend(gzip_prepend(res,b),a) == gzip_prepend(res,APPEND(a,b))",
    seq([gen(),cases,rw([thm("gzip_prepend"),@lists.thm("APPEND_ASSOC")])]))
  def("gpath",
    "gpath(\{source},\{original},\{prefix_bytes},\{remaining},\{start},\{left},(small : Bool)) == ("+
    "\{offset}+\{cap} == \{limit} && zrest(\{offset},\{original}) == \{remaining} && "+
    "\{source_len}-\{start} <= \{left} && (small → \{prefix_bytes} == NIL) && "+
    "\{whole} == gzip_prepend(gzip_walk(SUC(\{left}),SOME(\{cap}),\{source},\{start}),\{prefix_bytes}))")
}

///|
fn path_rules() -> Unit raise {
  let _ = lemma("gword_eq","∀ a : Num, ∀ b : Num, a < 4294967296 && b < 4294967296 → (((word(a) : Word[32]) == word(b)) == (a == b))",
    seq([strip(),rw([@equal.gsym(@words.thm("VAL_EQ"))]),val_words_tac(),rw([])]))
  let cases = @tactics.struct_cases_tac(@bool.spec(tm("(res : DecodeResult)"),@ind_types.cases("decodeResult")))
  let rr = @ind_types.distinctness("decodeResult")
  let _ = lemma("gfailed_join","∀ res : DecodeResult, ∀ prefix : \{bs}, ∀ n : Num, ∀ bound : Num, "+
    "∀ run : (Option[Num],Num) -> DecodeResult, (∀ xs : \{bs}, ∀ k : Num, res == Ok(xs,k) → LENGTH(xs) < 2147483648) && "+
    "word_ilt(gret(res),word(0)) → gret(gzip_prepend(gzip_join(res,n,SOME(bound),run),prefix)) == gret(res)",
    seq([gen(),cases,rw([thm("gzip_join"),thm("gzip_prepend"),thm("gret"),rr,@equal.gsym(rr),@ind_types.injectivity("decodeResult")]),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @meson.asm_meson_tac(ths([thm("zsmall_sign")]))]))
  let args = "∀ input : \{bs}, ∀ dict : \{bs}, ∀ prefix : \{bs}, ∀ buf : \{bs}, ∀ origin : Num, ∀ fuel : Num, ∀ tab : \{bs}, ∀ nw : Word[32], "
  let _ = lemma("gpath_error",args+"\{path} && \{cap} < 2147483648 && \{negative} → \{total_status} == \{range_result}",
    seq([rw([thm("gpath")]),strip(),@class.asm_cases_tac(tm(short)),
      @tactics.undisch_then(tm(negative),t=>@tactics.mp_tac(t)),
      arw([thm("gzip_walk")]),@tactics.disch_tac,@tactics.match_mp_tac(thm("gfailed_join")),
      arw([]),gen(),@tactics.disch_then(t=>@tactics.mp_tac(@drule.match_mp(thm("gzip_at_success"))(t))),
      @int.asm_arith_tac]))
  let _ = lemma("gpath_finish",args+"\{path} && (\{progress}) && \{consumed} == \{source_len} → \{whole} == Ok(\{actual},\{source_len})",
    seq([rw([thm("gpath")]),strip(),arw([thm("gzip_walk"),thm("gzip_join"),thm("gzip_prepend")])]))
  let _ = lemma("grest_append","∀ a : Num, ∀ n : Num, ∀ dict : \{bs}, a+n <= LENGTH(dict) → zrest(a+n,dict) == zrest(n,zrest(a,dict))",
    seq([strip(),@tactics.mp_tac(at("zrest_drop",["(n : Num)","(a : Num)",original])),
      @tactics.mp_tac(at("zrest_drop",["(n : Num)","0","zrest((a : Num),\{original})"])),
      have("(a : Num) <= \{limit}",@int.asm_arith_tac),
      have("(n : Num) <= \{limit}-(a : Num)",@int.asm_arith_tac),
      asimp([thm("zrest_length"),thm("zrest"),@arith.thm("ADD_CLAUSES")]),
      @tactics.disch_then(t=>rw([t])),strip(),arw([])]))
  let _ = lemma("gpath_more",args+"\{path} && (\{progress}) && !(\{consumed} == \{source_len}) → \{path_next}",
    seq([rw([thm("gpath")]),strip(),
      have("\{offset}+LENGTH(\{produced}) <= \{limit}",@int.asm_arith_tac),
      have("SUC(\{left}-1) == \{left}",@int.asm_arith_tac),
      @tactics.pop_assum(t=>rw([t])),
      arw([thm("gzip_walk"),thm("gzip_join"),thm("gzip_remaining"),thm("gprepend_assoc"),
        @lists.thm("LENGTH_APPEND")]),
      asimp([thm("grest_append"),thm("zrest_length")]),@int.asm_arith_tac]))
}

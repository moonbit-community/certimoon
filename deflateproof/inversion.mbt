///|
fn Format::option(_f : Format) -> String {
  "(if \{has} == word(0) { NONE } else { SOME(\{table_data}) })"
}

///|
fn Format::encoded(f : Format) -> String {
  if f.raw { "spec_deflate_raw_store(\{source})" } else if f.gzip {
    "spec_gzip_deflate_store(\{source})"
  } else { "spec_zlib_deflate_store(\{f.option()},\{source})" }
}

///|
fn Format::framing(f : Format) -> String {
  if f.raw { "0" } else if f.gzip { "18" } else { "(if \{has} == word(0) { 6 } else { 10 })" }
}

///|
fn Format::inverse(f : Format) -> String {
  let args = if f.raw {
    "spec_flate_dict_into(if \{has} == word(0) { NIL } else { \{table_data} },"
  } else if f.gzip {
    "spec_gzip_member_into("
  } else { "spec_zlib_dict_into(\{f.option()}," }
  let e = "SND(\{f.record_})"
  "(∀ z : \{bs}, ∀ limit : Num, \{source_len} <= limit → \{args}APPEND(\{e},z),limit) == Ok(\{source},LENGTH(\{e})))"
}

///|
fn Format::guarantee(f : Format) -> String {
  let size = "deflate_bound(\{source_len},\{f.framing()})"
  let exact = "\{f.record_} == (\{source_len},\{f.encoded()})"
  "(LENGTH(\{f.encoded()}) == \{size} && "+
    "(\{f.enabled} && \{size} <= \{cap} → \{f.result} == word(\{size}) && \{exact}) && "+
    "(\{f.enabled} && !(\{f.result} == \{full}) → \{exact} && \{f.inverse()}))"
}

///|
fn inversion_rules() -> Unit raise {
  let e = "enc_wire(\{head},\{source},(suffix : \{bs}))"
  let status = "enc_status((bad : Bool),\{mode},\{head},\{source},(suffix : \{bs}),\{cap})"
  let commit = "store_commit(\{head},\{source},(suffix : \{bs}),\{cap})"
  let enabled = "(!(bad : Bool) && \{mode} == word(0))"
  let _ = lemma("enc_success",
    "∀ bad : Bool, ∀ mode : Word[32], ∀ head : \{bs}, ∀ input : \{bs}, ∀ suffix : \{bs}, ∀ buf : \{bs}, "+
    "(\{enabled} && LENGTH(\{e}) <= \{cap} → \{status} == word(LENGTH(\{e})) && \{commit} == (\{source_len},\{e})) && "+
    "(\{enabled} && !(\{status} == \{full}) → \{commit} == (\{source_len},\{e}))",
    seq([gen(),rw([thm("enc_status"),thm("enc_wire"),thm("store_commit"),@lists.thm("LENGTH_APPEND"),@arith.thm("ADD_ASSOC")]),
      @class.asm_cases_tac(tm("\{origin}+LENGTH(spec_store_blocks(\{source}))+LENGTH((suffix : \{bs})) <= \{cap}")),
      arw([]),@class.asm_cases_tac(tm("(bad : Bool)")),arw([]),@class.asm_cases_tac(tm("\{mode} == word(0)")),arw([]),have("!(\{origin} > \{cap})",@int.asm_arith_tac),arw([])]))
  for name in ["raw","zlib","gzip"] {
    let f = format(name)
    let wire = "enc_wire(\{f.head},\{source},\{f.tail})"
    let prefix_ = if f.gzip { "" } else { "∀ has : Word[32], " }
    let vars = prefix_+"∀ input : \{bs}, ∀ tab : \{bs}, "
    let split = if name=="zlib" {[@class.asm_cases_tac(tm("\{has} == word(0)"))]} else {[]}
    let wire_th = lemma("enc_"+name+"_wire",vars+wire+" == \{f.encoded()}",
      seq([gen()]+split+[arw(["enc_wire","enc_head","enc_zsize","store_zhead","spec_deflate_raw_store",
        "spec_zlib_deflate_store","spec_gzip_deflate_store"].map(thm)+[@lists.thm("APPEND_NIL"),@lists.thm("APPEND")]),
        calc(),rw([@lists.thm("APPEND")])]))
    let length = lemma("enc_"+name+"_length",vars+"LENGTH(\{f.encoded()}) == deflate_bound(\{source_len},\{f.framing()})",
      seq([gen()]+split+[arw(["raw","zlib","dict","gzip"].map(tag=>thm("deflate_store_"+tag+"_length")))]))
    let ok = @simp.rewrite_rule(ths([wire_th,length]))(at("enc_success",[f.short,mode,f.head,source,f.tail,buf]))
    let _ = lemma("enc_"+name+"_guarantee",vars+"∀ mode : Word[32], ∀ nw : Num, ∀ buf : \{bs}, "+f.guarantee(),
      seq([gen(),rw([length]),@tactics.mp_tac(ok),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),arw([]),
        strip(),
        asimp([@pair.thm("SND"),thm("deflate_store_"+name+"_inverse")])]))
  }
}

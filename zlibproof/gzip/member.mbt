// Keep input positions absolute. buf is the unwritten suffix and prefix
// is already committed output. Each raw call owns only the suffix.

///|
let fixed = "gzip_fixed(\{source},\{start})"

///|
let name_end = "gzip_name(\{source},\{start})"

///|
let comment = "gzip_comment(\{source},\{start})"

///|
let span = "gzip_count(\{source},\{start},\{comment})"

///|
let head = "gzip_parse_header(\{source},\{start})"

///|
let valid = "gvalid(\{source},\{start})"

///|
let body_pos = "gstart(\{source},\{start})"

///|
let window = "val((nw : Word[32]))"

///|
let remaining = "(buf : List[Word[8]])"

///|
let cap = "LENGTH(\{remaining})"

///|
let prefix_bytes = "(prefix : List[Word[8]])"

///|
let offset = "LENGTH(\{prefix_bytes})"

///|
let full = "APPEND(\{prefix_bytes},\{remaining})"

///|
let short = "gshort((nw : Word[32]),\{table_data})"

///|
let ready = "!\{short} && \{valid}"

///|
let member_at = "gzip_member_at(SOME(\{cap}),\{source},\{start})"

///|
let raw = "zraw(\{source},\{cap},\{window},32768,\{body_pos},NIL)"

///|
let produced = "zout(\{raw})"

///|
let raw_ok = "zkind(\{raw}) == 0"

///|
let cursor = "zpos(\{raw})"

///|
let fits = "zraw_fits(\{source},\{remaining},(nw : Word[32]),\{raw})"

///|
let active_fits = "((\{ready}) → \{fits})"

///|
let consumed = "\{cursor}+8"

///|
let publication = "(\{ready} && \{raw_ok} && \{consumed} <= \{source_len})"

///|
let written = "(if \{ready} { \{produced} } else { NIL })"

///|
let range_result = "(if \{short} { word(4294967292) } else { gret(\{member_at}) } : Word[32])"

///|
fn member_rules() -> Unit raise {
  def("gshort","\{short} == (\{window} < 4096 || \{table_len} < 8192)")
  def("gvalid","\{valid} == !word_ilt(gheader(\{head}),word(0))")
  def("gstart","\{body_pos} == val(gheader(\{head}))")
  let vars = "∀ input : \{bs}, ∀ origin : Num, "
  let cases = seq([@tactics.mp_tac(at("gzip_header_cases",[source,start])),
    @tactics.disch_then(t=>@tactics.strip_assume_tac(t))])
  let simplify = seq([arw(["gstart","gvalid","gheader","gzip_member_at","gzip_body","gret"].map(thm)),
    asimp([thm("zsmall_sign")]),@tactics.conv_tac(@words.word_reduce_conv),arw([])])
  let _ = lemma("gheader_view",vars+"\{source_len} < 2147483648 → " +
    "((\{valid} → \{head} == Ok(NIL,\{body_pos}) && \{start}+10 <= \{body_pos} && \{body_pos} <= \{source_len}) && " +
    "(!\{valid} → \{head} == Invalid || \{head} == ChecksumMismatch))",
    seq([gen(),@tactics.disch_tac,cases,simplify,have("(h : Num) < 2147483648",@int.asm_arith_tac),
      val_words_tac(),asimp([thm("zsmall_sign")]),arw([])]))
  let _ = lemma("gheader_failure",vars+"∀ buf : \{bs}, \{source_len} < 2147483648 && !\{valid} → gret(\{member_at}) == gheader(\{head})",
    seq([strip(),@tactics.mp_tac(at("gheader_view",[source,start])),arw([]),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),simplify]))
  let _ = lemma("gmember_raw",vars+"∀ buf : \{bs}, ∀ nw : Word[32], \{source_len} < 2147483648 && \{valid} && 4096 <= \{window} → " +
    "\{member_at} == gzip_finish(raw_observe(\{raw}),input)",
    seq([strip(),@tactics.mp_tac(at("gheader_view",[source,start])),arw([]),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.mp_tac(at("zraw_refines_spec",[source,cap,window,"(NIL : \{bs})","32768",body_pos])),
      arw([thm("inflate_raw_seeded_empty"),thm("gzip_member_at"),thm("gzip_body")]),
      @tactics.disch_then(t=>rw([t]))]))
}

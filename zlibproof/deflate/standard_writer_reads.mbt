// Writer lookups return the complete packed cell. The field selector
// needs just the bounds supplied by enc_supply. In particular even an
// empty distance alphabet is safe while no distance pass is pending.

///|
let writer_tables : Array[String] = [
  "arr(val(\{wp})+64,APPEND(\{supply_cmds},\{fast_pool}))",
  "arr(val(\{wp})+329280,\{tariff_ll})","arr(val(\{wp})+330432,\{tariff_dl})",
  "arr(val(\{wp})+332352,\{supply_header})",
]

///|
let writer_scope : Array[String] = ["work : Word[32]","cmds : \{word_list}","pool : \{word_list}","ll : List[Num]","dl : List[Num]",
  "headerw : \{word_list}","numhdr : Num","wire : \{bs}","carry : Num","rembits : Num","dst : Word[32]","buf : \{bs}",
  "v2 : Word[32]","v5 : Word[32]","v6 : Word[32]","fp : \{rty}","rp : \{sassn}","labs : List[\{sassn}]"]

///|
let writer_req : String = "\{dest_bounds} && LENGTH(\{wire_bytes}) <= \{cap} && val(\{wp})+360512 <= 4294967296 && "+
  "LENGTH(\{supply_cmds})+LENGTH(\{fast_pool}) == 32768 && LENGTH(\{alpha_ll}) <= 286 && LENGTH(\{alpha_dl}) <= 30 && "+
  "LENGTH(\{supply_header}) == 384 && \{supply_limit} <= 384"

///|
fn writer_mem(p : String) -> String {
  stars(writer_tables+[output(p)],frame)
}

///|
let writer_body : String = writer_mem(prefix_bytes)

///|
let writer_reads : Array[String] = ["enc_write_command","enc_write_ll","enc_write_dist","enc_write_header"]

///|
fn writer_access() -> Unit raise {
  let l = @lists.thm
  let w = @words.thm
  let args = "∀ v : List[Value], ∀ l : List[Value], "+writer_scope[:6].to_owned().map(v=>"∀ \{v}, ").join("")+
    "∀ dst : Word[32], ∀ buf : \{bs}, ∀ prefix : \{bs}, ∀ fp : \{rty}, "
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let p = "word_add(\{wp},word_jshl((q : Word[32]),word(2)))"
  let data = region(writer_body)
  let parts = writer_tables+[output(prefix_bytes)]
  for z in [0,1,2,3] {
    let fr = region(stars(Array::makei(5,i=>i).filter(i=>i!=z).map(i=>parts[i]),frame))
    let offset = ["64","329280","330432","332352"][z]
    let field = [supply_cmds,tariff_ll,tariff_dl,supply_header][z]
    let ws = if z==0 {"APPEND(\{supply_cmds},\{fast_pool})"} else {field}
    let pos = "val(\{wp})+\{offset}"
    let q = as_word("q")
    let j = "val(\{q})"
    let load = @equal.conv_rule(beta(),at("enc_index_word",[v,lc,pos,fr,p,offset,j,ws]))
    let cond = ["LENGTH(cmds) <= 32768 && val(q) < LENGTH(cmds)","LENGTH(ll) <= 286 && val(q) < LENGTH(ll)",
      "LENGTH(dl) <= 30 && val(q) < LENGTH(dl)","LENGTH(headerw) == 384 && val(q) < 384"][z]
    let _ = lemma(writer_reads[z],args+"∀ q : Word[32], val(work)+360512 <= 4294967296 && \{cond} → "+
      "sl_triple(st(APPEND(v,\{values([p])}),l,\{data}),[Load(T_i32,NONE,0,\{offset})],"+
      "st(APPEND(v,\{values(["EL("+j+","+field+")"])}),l,\{data}))",
      seq([strip(),get_fact("enc_work_index",[wp,q]),@tactics.mp_tac(load),
        @tactics.thenl(@tactics.ants_tac,@list.List([seq([arw([l("LENGTH_APPEND"),thm("enc_book_size")]),@int.asm_arith_tac]),
          arw([@class.thm("ETA_AX"),l("EL_APPEND")]+star_rules())]))]))
  }
  let _ = lemma("enc_write_distance","∀ c : Num, c < 30 → "+
    "(if wasm_bool(word_uge((word(c) : Word[32]),word(4))) == word(0) {word(0)} else "+
    "{word_jushr(word_sub(word(c),word(2)),word(1))}) == (word(enc_dbits(c)) : Word[32])",
    seq([strip(),rw([thm("wasm_bool_zero"),thm("val_uge"),thm("enc_dbits")]),val_words_tac(),
      @class.asm_cases_tac(tm("(c : Num) >= 4")),arw([]),get_fact("enc_sub",["(c : Num)","2"]),
      have("DIV((c : Num)-2,2) == DIV(c,2)-1",@int.asm_arith_tac),
      arw([thm("enc_ushr_const_1"),w("word_ushr")]),val_words_tac(),calc(),arw([])]))
  let _ = lemma("enc_write_length","∀ a : Num, a < 285 && a >= 265 → "+
    "word_jushr(word_sub((word(a) : Word[32]),word(261)),word(2)) == word(enc_lbits(a))",
    seq([strip(),get_fact("enc_sub",["(a : Num)","261"]),arw([thm("enc_lbits"),thm("enc_ushr_const_2"),w("word_ushr")]),
      val_words_tac(),calc(),arw([])]))
}

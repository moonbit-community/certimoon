// The histogram is a proposal. Values may wrap, but both indices are
// checked by the Wasm before the corresponding updates. The tape is
// borrowed read-only, and the first scratch word holds the fixed price.

///|
let freq_tape = "arr(val(\{fast_tp}),\{workspace_tape})"
///|
let freq_front = "(frontws : \{word_list})"
///|
let freq_end = "(endws : \{word_list})"
///|
let freq_middle = "(bins : \{word_list})"
///|
let freq_split = "LENGTH(\{freq_front}) == 16 && LENGTH(\{freq_middle}) == 340 && LENGTH(\{freq_end}) == 7836"
///|
fn freq_words(bins : String) -> String {
  "APPEND(\{freq_front},APPEND(\{bins},\{freq_end}))"
}
///|
fn freq_mem(words : String) -> String {
  stars(["arr(val(\{order_base}),\{words})",freq_tape],frame)
}
///|
let freq_zeros = "REPLICATE(340,(word(0) : Word[32]))"
///|
fn frequency_rules() -> Unit raise {
  let w = @words.thm
  let p = order_base
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let more = "∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32], ∀ tp : Word[32], ∀ tape : \{word_list}, ∀ fp : \{rty}, "
  let addr = "word_sub(\{p},word(4294967232))"
  let rest = stars(["arr(val(\{p}),\{freq_front})","arr(val(\{p})+64+1360,\{freq_end})",freq_tape],frame)
  let fill = @equal.beta_rule(at("st_memory_fill_nonempty",[
    addr,as_word(zero),as_word("word(1360)"),v,lc,"words_bytes(\{freq_middle})",region(rest)]))
  let plus = @bool.gen_all(@words.bitblast_rule(tm("\{addr} == word_add(\{p},word(64))")))
  let _ = lemma("enc_freq_clear",more+"∀ frontws : \{word_list}, ∀ bins : \{word_list}, ∀ endws : \{word_list}, "+
    "val(base)+32768 <= 4294967296 && \{freq_split} → sl_triple(st(APPEND(v,\{values([addr,zero,"word(1360)"])}),l,\{region(freq_mem(freq_words(freq_middle)))}),"+
    "[Memory_fill],st(v,l,\{region(freq_mem(freq_words(freq_zeros)))}))",
    seq([strip(),get_fact("enc_dest",[p,"64"]),have("val(\{p})+64+1360 <= 4294967296",@int.asm_arith_tac),@tactics.mp_tac(fill),
      arw([plus,thm("arr_split"),thm("length_words_bytes"),@lists.thm("LENGTH_REPLICATE"),w("word_zx"),w("VAL_WORD_0"),
        @class.thm("ETA_AX")]),val_words_tac(),calc(),arw([thm("arr"),thm("enc_zero_heads")]+star_rules()),calc(),rw(star_rules())]))
  let i = "(i : Num)"
  let where_ = "word_add(\{fast_tp},word(4*\{i}))"
  let mem = region(freq_mem(std_scratch))
  let load = @equal.beta_rule(at("st_arr_load_offset",[v,lc,fast_tp,workspace_tape,
    region(order_mem(std_scratch)),as_word("word(\{i})"),"0","0"]))
  let _ = lemma("enc_freq_token",more+"∀ scratch : \{word_list}, ∀ i : Num, "+
    "val(tp)+131072 <= 4294967296 && LENGTH(tape) == 32768 && i < 32768 → "+
    "sl_triple(st(APPEND(v,\{values([where_])}),l,\{mem}),[Load(T_i32,NONE,0,0)],st(APPEND(v,\{values(["EL(i,tape)"])}),l,\{mem}))",
    seq([strip(),@tactics.mp_tac(load),arw([@class.thm("ETA_AX"),w("word_jshl"),w("VAL_WORD"),w("DIMINDEX_32")]+star_rules()),calc(),
      have("\{i} < 4294967296",@int.asm_arith_tac),asimp([w("WORD_SHL_WORD"),@arith.thm("MOD_LT"),@arith.thm("ADD_CLAUSES")]),calc(),arw(star_rules())]))
  let _ = lemma("enc_freq_first","∀ a : \{word_list}, ∀ b : \{word_list}, LENGTH(a) == 16 → HD(APPEND(a,b)) == HD(a)",
    seq([@lists.list_induct_tac,rw([@lists.thm("LENGTH"),@lists.thm("APPEND"),@lists.thm("HD"),arith("!(0 == 16)")])]))
}

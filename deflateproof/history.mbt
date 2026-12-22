///|
fn span_length(n : String,i : String) -> String {
  "(if \{i} == 0 && \{n} < 32768 { \{n} } else { 32768 })"
}

///|
fn span_pointer(n : String,i : String) -> String {
  "(if \{i} == 0 { word_add(\{hp},word(\{n}-32768)) } else { word_add(\{src},word(\{i}-32768)) })"
}

///|
let window_ptr : String = span_pointer(hn,start)

///|
let window_len : String = span_length(hn,start)

///|
fn history_spec(pointer : Bool) -> FunctionSpec {
  let args = if pointer { [hp,"word(\{hn})",src,"word(\{idx})"] } else { ["word(\{hn})","word(\{idx})"] }
  let vars = if pointer { ["hp","hlen","src","idx"] } else { ["hlen","idx"] }
  let post = if pointer { span_pointer(hn,idx) } else { "word(\{span_length(hn,idx)})" }
  function_spec(if pointer { "history_ptr" } else { "history_size" },vars+["zfact"],args,0,frame,post,frame,
    requires="(zfact : Bool) && \{hn} < 2147483648 && \{idx} < 2147483648 && (!(\{idx} == 0) → 32768 <= \{idx})",ensures="zfact")
}

///|
fn history_vc() -> @tactics.Tactic raise {
  seq([get_fact("enc_test",[idx,"0"]),rw([thm("zand_bool"),thm("wasm_bool_zero"),thm("val_ult"),thm("val_ugt")]),
    val_words_tac(),arw([]),@tactics.repeat_tac(seq([@class.cond_cases_tac,arw([])])),
    @tactics.try_tac(solve(@int.asm_arith_tac)),
    @tactics.try_tac(seq([get_fact("enc_sub",[hn,"32768"]),arw([])])),
    @tactics.try_tac(seq([get_fact("enc_sub",[idx,"32768"]),arw([])])),
    have("\{hn}-32768 == 0",@int.asm_arith_tac),arw([])])
}

///|
fn history_entry() -> @tactics.Tactic raise {
  seq([get_fact("enc_progress",path_args,tac=arw([])),rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),@int.asm_arith_tac])
}

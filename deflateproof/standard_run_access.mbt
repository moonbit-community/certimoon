// Run proposals start 45 words into the space after the CL book. Output
// starts just after the prepared counts and the nc transmitted widths.

///|
let check_nr = "(nr : Num)"

///|
let check_nc = "(nc : Num)"

///|
let check_off = "(\{check_nc}+1)"

///|
let check_ws = "(ws : \{word_list})"

///|
let check_initial = "(fields0 : \{word_list})"

///|
let check_proposed = "(runsw : \{word_list})"

///|
let check_cl = "enc_book(\{alpha_cl})"

///|
let check_vars : Array[String] = ["base","ll","dl","cl","nc","nr","runsw","fields0"]

///|
let check_req : String = repeat_tree+" && "+record_cl+" && LENGTH(\{check_proposed}) == 429 && 4 <= \{check_nc} && nc <= 19 && "+
  "1 <= \{check_nr} && nr <= \{repeat_size} && LENGTH(\{check_initial}) == 384"

///|
let check_arg : Array[String] = [order_base,"word(LENGTH(\{alpha_ll}))","word(LENGTH(\{alpha_dl}))","word(\{check_nc})","word(\{check_nr})"]

///|
let check_extra : Array[String] = ["arr(val(\{order_base})+2816,\{check_cl})","arr(val(\{order_base})+2892,\{check_proposed})"]

///|
fn check_parts(ws : String) -> Array[String] {
  repeat_parts+check_extra+["arr(val(\{order_base})+4608,\{ws})"]
}

///|
fn check_mem(ws : String) -> String {
  stars(check_parts(ws),frame)
}

///|
let check_data : String = check_mem(check_ws)

///|
let check_item = "EL(45+\{stream_i},\{check_proposed})"

///|
let check_ptr = "word_add(\{order_base},word(4*(\{check_nc}+\{stream_i})))"

///|
let check_access : Array[String] = ["enc_check_item","enc_check_code","enc_check_store"]

///|
fn run_access_rules() -> Unit raise {
  let a = @arith.thm
  let w = @words.thm
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let i = stream_i
  let x = as_word("x")
  let q = as_word("q")
  let b = order_base
  let base = "val(\{b})"
  let _ = lemma("enc_run_extra","∀ x : Word[32], val(word_jushr(x,word(8))) < 16777216",
    seq([gen(),@tactics.mp_tac(@bool.ispec(tm(x),w("VAL_BOUND"))),
      rw([w("word_jushr"),w("DIMINDEX_32"),w("VAL_WORD_USHR"),w("VAL_WORD")]),
      calc(),asimp([a("RDIV_LT_EQ"),arith("!(256 == 0)")]),@int.arith_tac]))
  let vars = "∀ v : List[Value], ∀ l : List[Value], "+repeat_scope+
    "∀ cl : List[Num], ∀ runsw : \{word_list}, ∀ ws : \{word_list}, "
  let arr = check_parts(check_ws)
  let data = region(check_data)
  for z in [0,1,2] {
    let item = z==0
    let store = z==2
    let slot = [3,2,4][z]
    let fr = region(stars(Array::makei(5,k=>k).filter(k=>k!=slot).map(k=>arr[k]),frame))
    let at_ = ["2892","2816","4608"][z]
    let pos = ["3072","2816","4612"][z]
    let idx = ["45+\{i}","val(\{q})","\{check_off}+\{i}"][z]
    let ws = [check_proposed,check_cl,check_ws][z]
    let k = if item {i} else if store {"(\{check_nc}+\{i})"} else {"val(\{q})"}
    let addr = if store {check_ptr} else {
      "word_add(\{b},word_jshl("+(if item {"word(\{i})"} else {q})+",word(2)))"
    }
    let args = [v,lc,"\{base}+\{at_}",fr,addr,pos,idx,ws]+(if store {[x]} else {[]})
    let rule = @equal.conv_rule(beta(),at(if store {"enc_index_store"} else {"enc_index_word"},args))
    let extra = ["∀ i : Num, ","∀ q : Word[32], ","∀ nc : Num, ∀ i : Num, ∀ x : Word[32], "][z]
    let cond = ["LENGTH(runsw) == 429 && i < 316","LENGTH(cl) == 19 && val(q) < 19","LENGTH(ws) == 384 && nc <= 19 && i < 316"][z]
    let top = if store {"v"} else {"APPEND(v,\{values(["EL("+idx+","+ws+")"])})"}
    let out = if store {region(check_mem("list_update(\{check_ws},\{idx},\{x})"))} else {data}
    let ins = if store {"Store"} else {"Load"}
    let arg = if store {[addr,x]} else {[addr]}
    let prep = if store {@tactics.all_tac} else {
      seq([get_fact("enc_shl",["2",k]),@tactics.pop_assum(t=>@tactics.mp_tac(t)),rw([w("WORD_VAL")]),calc(),@tactics.disch_tac])
    }
    let _ = lemma(check_access[z],vars+extra+"\{base}+32768 <= 4294967296 && \{cond} → "+
      "sl_triple(st(APPEND(v,\{values(arg)}),l,\{data}),[\{ins}(T_i32,NONE,0,\{pos})],st(\{top},l,\{out}))",
      seq([strip(),prep,get_fact("enc_dest",[b,"4*\{k}"]),@tactics.mp_tac(rule),
        @tactics.thenl(@tactics.ants_tac,@list.List([seq([arw([thm("enc_book_size")]),@int.asm_arith_tac]),
          arw([@class.thm("ETA_AX")]+star_rules())]))]))
  }
}

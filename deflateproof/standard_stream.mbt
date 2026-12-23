// A run prefix can be prefixed to any successful continuation. This
// matches the fuel parameter of run_stream without assuming that there
// is one output width per run.

///|
let stream_fields = "(fields : \{fast_fields_ty})"

///|
let stream_off = "(off : Num)"

///|
let stream_total = "(total : Num)"

///|
let stream_i = "(i : Num)"

///|
let stream_prefix = "widths_take(\{repeat_j},\{width_ls})"

///|
let stream_cont = "enc_run_cont(\{alpha_cl},\{width_ls},\{repeat_j},\{stream_fields})"

///|
let stream_pos = "enc_fields_at(\{feed_words},\{stream_off},\{stream_fields})"

///|
let stream_state = "enc_run_prefix(\{alpha_cl},\{width_ls},\{stream_off},\{stream_i},\{repeat_j},\{repeat_x},\{stream_total},\{feed_words})"

///|
let stream_vars = "∀ cl : List[Num], ∀ ls : List[Num], ∀ off : Num, ∀ i : Num, ∀ total : Num, ∀ ws : \{word_list}, "

///|
let stream_valid : String = "LENGTH(\{stream_fields}) == \{stream_i} && \{stream_pos} && packet_legal(fields) && "+
  "(∀ p : Num, field_end(fields,p) == p+\{stream_total}) && \{stream_cont}"

///|
fn run_stream_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  let ls = width_ls
  let i = stream_i
  let off = stream_off
  let n = repeat_len
  let j = repeat_j
  let v = record_v
  let cl = alpha_cl
  let fs = stream_fields
  let fuel = "(fuel : Num)"
  let t = stream_total
  let ws = feed_words
  let p = fast_cursor
  let ip = fast_ip
  let q = "(q : Num)"
  let u = record_u
  let y = record_y
  let f = "EL((b : Num),\{fs})"
  let matching = repeat_same(n).replace_all(old=repeat_x,new=v)
  let full = "\{record_ok} && \{j}+\{n} <= LENGTH(\{ls}) && \{matching}"
  def("enc_fields_at","\{stream_pos} == (∀ b : Num, b < LENGTH(fields) → FST(\{f}) <= 15 && "+
    "EL(off+b,ws) == word(FST(\{f})+256*SND(\{f})))")
  let _ = lemma("enc_fields_add","∀ ws : \{word_list}, ∀ off : Num, ∀ fields : \{fast_fields_ty}, ∀ k : Num, ∀ y : Num, "+
    "enc_fields_at(ws,off,fields) && k <= 15 && off+LENGTH(fields) < LENGTH(ws) → "+
    "enc_fields_at(list_update(ws,off+LENGTH(fields),word(k+256*y)),off,APPEND(fields,[(k,y)]))",
    seq([rw([thm("enc_fields_at"),l("LENGTH_APPEND"),l("LENGTH")]),strip(),
      @tactics.thenl(@class.asm_cases_tac(tm("(b : Num) < LENGTH(\{fs})")),@list.List([
        seq([have("!(\{off}+(b : Num) == off+LENGTH(\{fs})) && !(off+LENGTH(fields) == off+b) && off+b < LENGTH(\{ws})",
          @int.asm_arith_tac),@logic.split_conjs(),asimp([l("EL_APPEND"),thm("el_list_update_other")])]),
        seq([have("(b : Num) == LENGTH(\{fs})",@int.asm_arith_tac),
          asimp(pair+[l("EL_APPEND"),l("EL"),l("HD"),thm("el_list_update"),arith("∀ k : Num, !(k < k) && k-k == 0")])]),
      ]))]))
  let _ = lemma("enc_last_repeat","∀ span : Num, ∀ value : Num, ∀ ls : List[Num], 1 <= span → LAST(APPEND(ls,REPLICATE(span,value))) == value",
    seq([strip(),have("\{n} == SUC(span-1)",@int.asm_arith_tac),
      @tactics.pop_assum(t=>@simp.once_rewrite_tac(ths([t]))),
      @tactics.mp_tac(at("replicate_shift",["\{n}-1",v,"(NIL : List[Num])"])),
      rw([l("APPEND_NIL")]),@tactics.disch_then(t=>rw([@equal.gsym(t),l("APPEND_ASSOC")])),rw([l("LAST_APPEND"),l("NOT_CONS_NIL"),l("LAST")])]))
  let end_ = "field_end(\{fs},\{p})"
  let start = "run_stream(\{fuel},\{cl},\{ip},\{end_},\{stream_prefix},\{q},\{ls})"
  def("enc_run_cont","\{stream_cont} == (∀ ip : \{bs}, ∀ p : Num, ∀ q : Num, ∀ fuel : Num, "+
    "write_fields(fields,ip,p) && \{start} → run_stream(LENGTH(fields)+fuel,cl,ip,p,NIL,q,ls))")
  let common = "∀ cl : List[Num], ∀ ls : List[Num], "+record_scope
  let last = "LENGTH(\{stream_prefix}) == j && (!(j == 0) → LAST(\{stream_prefix}) == prev)"
  let args = [cl,ls,record_s,record_e,repeat_k,n,v,j,repeat_x]
  let decode = get_fact("enc_run_decode",args+[ip,end_],tac=arw([]))
  let _ = lemma("enc_run_consume",common+"∀ fields : \{fast_fields_ty}, \{full} && \{last} && \{stream_cont} → "+
    "enc_run_cont(cl,ls,j+span,APPEND(fields,[(\{u},\{y})]))",
    seq([rw([thm("enc_run_cont"),thm("write_fields_append"),thm("write_fields"),thm("field_end_append"),
        thm("field_end"),l("LENGTH_APPEND"),l("LENGTH"),arith("∀ a : Num, ∀ b : Num, a+SUC(0)+b == a+SUC(b)")]+pair),
      strip(),get_fact("enc_run_word",[cl]+args[2:].to_owned(),tac=arw([])),decode,
      @tactics.first_assum(@tactics.match_mp_tac),arw([thm("run_stream")]),@tactics.disj2_tac,
      exs(["\{end_}+\{u}",n,v]),@tactics.undisch_tac(tm(matching)),rw([thm("enc_repeated")]),
      @tactics.disch_then(t=>both([t])),arw([]),@int.asm_arith_tac]))
  def("enc_run_prefix","\{stream_state} == (\{last} && (∃ fields : \{fast_fields_ty}, \{stream_valid}))")
  let _ = lemma("enc_run_start","∀ cl : List[Num], ∀ ls : List[Num], ∀ off : Num, ∀ ws : \{word_list}, "+
    "enc_run_prefix(cl,ls,off,0,0,0,0,ws)",
    seq([gen(),rw([thm("enc_run_prefix"),thm("widths_take"),l("LENGTH")]),exs(["(NIL : \{fast_fields_ty})"]),
      rw([thm("enc_fields_at"),thm("packet_legal"),thm("field_end"),thm("enc_run_cont"),l("LENGTH"),
        a("ADD_CLAUSES"),thm("write_fields"),thm("widths_take"),arith("∀ b : Num, !(b < 0)")])]))
  let _ = lemma("enc_run_next",stream_vars+record_scope+"\{stream_state} && \{full} && off+i < LENGTH(ws) → "+
    "enc_run_prefix(cl,ls,off,i+1,j+span,value,total+(k+\{record_w}),list_update(ws,off+i,\{record_word}))",
    seq([rw([thm("enc_run_prefix")]),strip(),
      get_fact("enc_run_word",[cl]+args[2:].to_owned(),tac=arw([])),
      get_fact("enc_run_consume",args+[fs],tac=arw([])),
      get_fact("enc_fields_add",[ws,off,fs,u,y],tac=seq([arw([]),@int.asm_arith_tac])),
      get_fact("enc_last_repeat",[n,v,stream_prefix]),
      @tactics.undisch_then(tm("LENGTH(\{fs}) == \{i}"),t=>seq([both([t]),@tactics.assume_tac(t)])),
      @tactics.undisch_tac(tm(matching)),rw([thm("enc_repeated")]),
      @tactics.disch_then(a=>rw([a])),arw([l("LENGTH_APPEND"),l("LENGTH_REPLICATE")]),
      exs(["APPEND(\{fs},[(\{u},\{y})])"]),arw([thm("packet_append"),thm("packet_legal"),thm("field_end_append"),
        thm("field_end"),l("LENGTH_APPEND"),l("LENGTH"),arith("SUC(0) == 1")]+pair),strip(),arw([]),@int.asm_arith_tac]))
  let _ = lemma("enc_run_at_end","∀ fuel : Num, ∀ cl : List[Num], ∀ ip : \{bs}, ∀ q : Num, ∀ ls : List[Num], "+
    "run_stream(fuel,cl,ip,q,ls,q,ls)",seq([@nums.induct_tac,rw([thm("run_stream")])]))
  let _ = lemma("enc_run_complete",stream_vars+"∀ prev : Num, enc_run_prefix(cl,ls,off,i,LENGTH(ls),prev,total,ws) && i <= LENGTH(ls) → "+
    "(∃ fields : \{fast_fields_ty}, LENGTH(fields) == i && \{stream_pos} && packet_legal(fields) && "+
    "(∀ p : Num, field_end(fields,p) == p+total) && (∀ ip : \{bs}, ∀ p : Num, write_fields(fields,ip,p) → "+
    "run_stream(LENGTH(ls),cl,ip,p,NIL,p+total,ls)))",
    seq([rw([thm("enc_run_prefix"),thm("enc_run_cont")]),strip(),exs([fs]),arw([]),strip(),
      @tactics.first_x_assum(h=>{
        let inst = specialize(h,[ip,p,"\{p}+\{t}","LENGTH(\{ls})-\{i}"])
        @tactics.mp_tac(inst)
      }),have("\{i}+(LENGTH(\{ls})-i) == LENGTH(ls)",@int.asm_arith_tac),arw([thm("enc_width_end"),thm("enc_run_at_end")])]),kind="theorem")
}

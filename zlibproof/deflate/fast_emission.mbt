// The wire, carry and remaining bit count describe a single target
// throughout the inner loop. The cursor counts tape words. The rank
// counts the symbol and distance passes still owed, including EOB.

///|
let emit_temps : Array[Int] = [12,13,21,22,25,29,35]

///|
let emit_private = "∃ prefix : \{bs}, ∃ n : Num, ∃ x : Num, "

///|
let emit_cursor = "∃ j : Num, ∃ second : Bool, ∃ prev : Word[32], ∃ fields : \{fast_fields_ty}, "

///|
let emit_req : String = "\{dest_bounds} && LENGTH(\{wire_bytes}) <= \{cap} && val(\{fast_tp})+131072 <= 4294967296 && "+
  "LENGTH(\{feed_words})+LENGTH(\{fast_pool}) == 32768"

///|
let emit_ready : String = "\{emit_req} && n <= 25 && x < EXP(2,n) && \{backlog}"

///|
let emit_vars : String = "∀ wire : \{bs}, ∀ carry : Num, ∀ rembits : Num, ∀ dst : Word[32], ∀ buf : \{bs}, "+
  "∀ tp : Word[32], ∀ ws : \{word_list}, ∀ pool : \{word_list}, ∀ k : Num, ∀ rp : \{sassn}, "

///|
let emit_table = "arr(val(\{fast_tp}),APPEND(\{feed_words},\{fast_pool}))"

///|
fn emit_mem(p : String) -> String {
  stars([emit_table,output(p)],frame)
}

///|
fn emit_regs() -> Array[String] {
  let lc = Array::makei(37,j=>"v\{j}")
  lc[9] = "word(j)"
  lc[10] = "word_add(dst,word(\{pos}))"
  lc[11] = "word(n)"
  lc[14] = "word(x)"
  lc[19] = "prev"
  lc[20] = "word(LENGTH(ws))"
  lc[33] = "tp"
  lc[34] = "wasm_bool(second)"
  for i in emit_temps { lc[i] = "t\{i}" }
  lc
}

///|
fn emit_hidden(js : Array[Int]) -> String {
  js.map(j=>"∃ t\{j} : Word[32], ").join("")
}

///|
fn emit_state(rank : String, cond : String, drained : Bool) -> String {
  let lc = emit_regs()
  let hold = if drained {"n < 8"} else {"true"}
  let feed = "enc_feed(\{rank},ws,j,second,prev,fields)"
  state_lambda+"vs == NIL && ("+emit_private+emit_cursor+emit_hidden(emit_temps)+
    "\{emit_ready} && \{feed} && (\{cond}) && \{hold} && lc == \{values(lc)} && \{emit_mem(prefix_bytes)}(h))"
}

///|
fn emit_exit() -> String {
  let lc = emit_regs()
  lc[9] = "word(LENGTH(ws)+1)"
  lc[10] = "word_add(dst,word(LENGTH(wire)))"
  lc[11] = "word(rembits)"
  lc[14] = "word(carry)"
  lc[34] = zero
  state_lambda+"vs == NIL && (∃ prev : Word[32], "+emit_hidden(emit_temps)+
    "\{emit_req} && rembits < 8 && carry < EXP(2,rembits) && lc == \{values(lc)} && \{emit_mem(wire_bytes)}(h))"
}

///|
fn emit_selected() -> String {
  let lc = emit_regs()
  lc[21] = "word(c)"
  lc[25] = "word(width)"
  lc[29] = "word(extra)"
  lc[35] = "word(y)"
  state_lambda+"vs == NIL && ("+emit_private+emit_cursor+
    "∃ m : Num, ∃ tail : \{fast_fields_ty}, ∃ c : Num, ∃ width : Num, ∃ extra : Num, ∃ y : Num, "+
    emit_hidden([12,13,22])+"\{emit_ready} && n < 8 && k == SUC(m) && "+
    "enc_slice(c,width,extra,y,fields,tail) && enc_feed(m,ws,j,second,prev,tail) && "+
    "lc == \{values(lc)} && \{emit_mem(prefix_bytes)}(h))"
}

///|
fn emit_loaded() -> String {
  let lc = emit_regs()
  lc[34] = zero
  state_lambda+emit_private+"∃ j : Num, ∃ prev : Word[32], ∃ fields : \{fast_fields_ty}, "+
    "∃ m : Num, ∃ tail : \{fast_fields_ty}, "+feed_vars.replace_all(old="∀",new="∃")+emit_hidden(emit_temps)+
    "\{emit_ready} && n < 8 && k == SUC(m) && \{feed_limits} && "+
    "enc_slice(fixed_code(a),fixed_width(a),enc_lbits(a),b,fields,tail) && "+
    "enc_feed(m,ws,j+1,a > 256,\{feed_packed},tail) && vs == \{values([feed_packed])} && "+
    "lc == \{values(lc)} && \{emit_mem(prefix_bytes)}(h)"
}

///|
fn emit_choose() -> Unit raise {
  let l = @lists.thm
  let w = @words.thm
  let b = "(b : Num)"
  let a = "(a : Num)"
  let c = "(c : Num)"
  let d = "(d : Num)"
  let j = feed_index
  let m = "(m : Num)"
  let fields = backlog_fs
  let tail = feed_tail
  let locals = [prefix_bytes,packet_n,packet_x]
  let (distance,literal,length) = field_tactics([1,2,9,14,19].map(i=>thm("enc_ushr_const_\{i}")))
  let rules = [thm("wasm_bool_zero"),thm("val_ugt")]
  let check = seq([get_fact("enc_feed_position",feed_args,tac=arw([])),both(rules),val_words_tac()])
  let dist = seq([check,get_fact("enc_feed_distance",feed_args,tac=arw([])),@logic.subst_only("prev"),
    exs(locals+[j,"false",fields,m,tail,c,"5","enc_dbits(\{c})",d]),
    arw([@wasm.thm("wasm_bool")]),distance])
  let exit = seq([check,have("LENGTH(\{feed_words}) < \{j}",@int.asm_arith_tac),
    have("\{fields} == NIL",@meson.asm_meson_tac(ths([]))),
    get_fact("enc_backlog_end",backlog_args,tac=arw([])),
    have("\{j} == LENGTH(\{feed_words})+1",@int.asm_arith_tac),
    @logic.subst_only("prefix"),@logic.subst_only("x"),@logic.subst_only("n"),
    arw([thm("enc_empty_stack"),@wasm.thm("wasm_bool")])])
  let load = seq([check,both([@equal.gsym(w("VAL_EQ"))]),val_words_tac(),
    rw([l("LENGTH_APPEND")]),arw([]),@int.asm_arith_tac])
  let input = (sentinel : Bool)=>seq([check,both([@equal.gsym(w("VAL_EQ"))]),val_words_tac(),
    have(if sentinel {"\{j} == LENGTH(\{feed_words})"} else {"\{j} < LENGTH(\{feed_words})"},@int.asm_arith_tac),
    get_fact("enc_feed_symbol",feed_args,tac=seq([@tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([@tactics.first_assum(t=>@tactics.accept_tac(t)),@int.asm_arith_tac]))])),
    exs(locals+[j,fields,m,tail,a,b,c,d]),
    if sentinel {@logic.subst_only("j")} else {have("!(\{j} == LENGTH(\{feed_words}))",@int.asm_arith_tac)},
    if sentinel {@tactics.all_tac} else {@tactics.pop_assum(t=>both([t]))},
    both([l("EL_APPEND"),@arith.thm("ADD_CLAUSES")]),arw([@wasm.thm("wasm_bool")]),val_words_tac(),arw([])])
  let pick = seq([exs(["(prefix' : \{bs})","(n' : Num)","(x' : Num)","(j' : Num)+1","\{a} > 256","(fields' : \{fast_fields_ty})",m,tail,"fixed_code(\{a})","fixed_width(\{a})","enc_lbits(\{a})",b]),
    arw([@equal.gsym(w("WORD_ADD"))])])
  let done = emit_exit()
  let dec = emit_state("m","m < k",false).replace_all(old="(∃ prefix",new="(∃ m : Num, ∃ prefix")
  let labels = "CONS(\{done},CONS(\{dec},labs))"
  let ops = field_ops("local.get 34\nif\ni32.const 5",114)
  let chosen = fragment("fast_emit_choose",emit_vars+fast_regs(emit_regs()),"rp",emit_state("k","true",true),
    ops,emit_selected(),labels,[dist,@int.arith_tac,exit,input(true),load,input(false),seq([pick,literal]),seq([pick,length])],
    afters=[emit_loaded()],rules=store_rules)
  @logic.record("enc_fast_emit_choose_bound",@bool.gen_all(@bool.disch_all(chosen.term)),kind="lemma")
  emit_append(chosen,done,dec,labels)
}

///|
fn emit_append(chosen : Fragment,done : String,dec : String,labels : String) -> Unit raise {
  let w = @words.thm
  let a = @arith.thm
  let c = "(c : Num)"
  let width = "(width : Num)"
  let extra = "(extra : Num)"
  let m = "(m : Num)"
  let y = packet_y
  let hold = packet_x
  let n = packet_n
  let code = "reverse_bits(\{width},\{c})"
  let joined = "(\{code}+EXP(2,\{width})*\{y})"
  let size = "(\{width}+\{extra})"
  let next = "\{hold}+EXP(2,\{n})*\{joined}"
  let slice = "enc_slice(\{c},\{width},\{extra},\{y},\{backlog_fs},\{feed_tail})"
  let open_ = seq([
    get_fact("enc_backlog_slice",backlog_args+[c,width,extra,y,feed_tail],tac=arw([])),
    @tactics.undisch_then(tm(slice),t=>{
      let facts = @bool.conjuncts_rule(@simp.rewrite_rule(ths([thm("enc_slice")]))(t)).to_array()
      seq(facts[:5].to_owned().map(x=>@tactics.assume_tac(x)))
    }),
    get_fact("enc_permutation",[c,width],tac=arw([])),
    @tactics.assume_tac(at("reverse_bits_bound",[width,c]))])
  let enough = seq([arw([]),@int.asm_arith_tac])
  let push = seq([open_,get_fact("enc_append_i32",[width,extra,code,y],tac=enough),
    get_fact("append_bits_bound",[width,extra,code,y],tac=enough),
    get_fact("enc_append_i32",[n,size,hold,joined],tac=enough),
    get_fact("append_bits_bound",[n,size,hold,joined],tac=enough),
    exs([m,prefix_bytes,"\{n}+\{size}",next,feed_index,feed_second,feed_tail]),
    both([thm("append_bits"),@pair.thm("FST"),@equal.gsym(w("WORD_ADD"))]),
    arw([thm("enc_empty_stack"),a("ADD1")]),@int.asm_arith_tac])
  let ops = field_ops("local.get 14\nlocal.get 21\ni32.const 1",61)
  let emit = fragment("fast_emit_append",emit_vars+fast_regs(emit_regs()),"rp",emit_selected(),
    ops,done,labels,[@int.arith_tac,push])
  let step = chosen.then_(emit)
  @logic.record("enc_fast_emit_field",@bool.gen_all(step.safe),kind="theorem")
  @logic.record("enc_fast_emit_field_bound",@bool.gen_all(@bool.disch_all(step.term)),kind="theorem")
  emit_loop(step,done,dec)
}

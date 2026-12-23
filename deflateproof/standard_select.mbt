// Each successful pass takes one pending field. All four cases
// rejoin with its width in local 15 and its bits on the stack.

///|
let writer_hidden : Array[String] = ["prefix : \{bs}","n : Num","x : Num","fields : \{fast_fields_ty}",
  "idx : Num","j : Num","second : Bool","prev : Word[32]","ew : Num","ey : Num",
  "t9 : Word[32]","t12 : Word[32]","t15 : Word[32]","t16 : Word[32]"]

///|
let writer_regs : Array[String] = ["work","word(LENGTH(cmds))","v2","word(numhdr)","word_add(dst,word(LENGTH(prefix)))","v5","v6",
  "word(n)","word(x)","t9","word(ew)","prev","t12","word(j)","word(idx)","t15","t16","wasm_bool(second)"]

///|
let writer_hold : String = "\{writer_req} && n <= 25 && x < EXP(2,n) && \{backlog} && \{supply_state} && (!(ew == 0) → t16 == word(ey))"

///|
fn writer_join(vs : Array[String],lc : Array[String],vars : Array[String],fact : String) -> String {
  state_lambda+"vs == \{values(vs)} && ("+vars.map(v=>"∃ \{v}, ").join("")+fact+" && lc == \{values(lc)} && \{writer_body}(h))"
}

///|
fn writer_state(test_ : String) -> String {
  writer_join([],writer_regs,writer_hidden,writer_hold+" && "+test_)
}

///|
fn writer_done() -> String {
  let lc = writer_regs[:7].to_owned()+["word(rembits)","word(carry)"]+Array::makei(9,i=>"t\{9+i}")
  lc[4] = "word_add(dst,word(LENGTH(wire)))"
  state_lambda+"vs == NIL && ("+emit_hidden(Array::makei(9,i=>i+9))+
    "\{writer_req} && rembits < 8 && carry < EXP(2,rembits) && lc == \{values(lc)} && \{writer_mem(wire_bytes)}(h))"
}

///|
fn writer_selected(k : Int) -> String {
  let lc = writer_regs.copy()
  let tag = ["width : Num","y : Num","tail : \{fast_fields_ty}"]
  let fact = "\{writer_req} && n < 8 && x < EXP(2,n) && \{backlog} && LENGTH(fields) == \{rank} && "+
    "fields == CONS((width,y),tail) && width <= 15 && y < EXP(2,width)"
  if k==2 {
    lc[11] = feed_packed
    lc[17] = zero
    lc[10] = zero
    return writer_join([],lc,tag+["a : Num","b : Num","c : Num","d : Num"],
      fact+" && "+feed_limits+" && j <= LENGTH(cmds) && a < LENGTH(ll) && "+
      "EL(a,\{tariff_ll}) == word(width+256*y) && "+supply_rest(3,feed_tail))
  }
  let temps = if k==1 {["t9 : Word[32]","t15 : Word[32]","t16 : Word[32]"]} else {["t9 : Word[32]","t12 : Word[32]","t16 : Word[32]"]}
  if k==1 {lc[12]="word(width+256*y)"} else {lc[15]="word(width)"}
  let vars = writer_hidden[4:10].to_owned()+tag+temps
  let stack = if k==1 {[]} else {["word(x)","word(y)"]}
  state_lambda+vars.map(v=>"∃ \{v}, ").join("")+"vs == \{values(stack)} && "+
    fact+" && enc_supply(tail,"+(supply_globals+supply_cursor).join(",")+") && (!(ew == 0) → t16 == word(ey)) && lc == \{values(lc)} && \{writer_body}(h)"
}

///|
fn writer_step() -> Fragment raise {
  let ready = "n < 8 && LENGTH(fields) == \{rank}"
  let normal = ready
  let nohead = normal+" && !(idx < numhdr)"
  let nodist = nohead+" && !second"
  let done = writer_done()
  let dec = writer_state("LENGTH(fields) < \{rank}")
  let hold = (s : String)=>join_state(writer_regs,writer_hold+" && "+s,writer_body)
  let idle = (s : String)=>hold(s).replace_all(old=supply_extra,new="0").replace_all(old="word(ew)",new=zero).replace_all(old="ew == 0",new="0 == 0")
  let vars = (writer_scope+["r : Num"]+writer_hidden).map(s=>"∀ \{s}, ").join("")
  let ops = std_writer_ops()
  let w = @words.thm
  let l = @lists.thm
  let ew = supply_extra
  let idx = supply_h
  let j = feed_index
  let count = "LENGTH(\{supply_cmds})"
  let width = "(width : Num)"
  let y = packet_y
  let f = [width,y,feed_tail]
  let nums = ["(a : Num)","(b : Num)","(c : Num)","(d : Num)"]
  let a = nums[0]
  let c = nums[2]
  let still = supply_args.copy()
  still[10] = "0"
  let add = @equal.gsym(w("WORD_ADD"))
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  let ar = seq([arw([]),@int.asm_arith_tac])
  let comp = [thm("val_ugt"),thm("val_ult"),thm("val_uge"),thm("zand_bool"),thm("wasm_bool_zero")]
  let gate = seq([get_fact("enc_supply_cursor",supply_args,tac=arw([])),@tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(w("VAL_EQ"))]))),val_words_tac()])
  let extra = seq([gate,get_fact("enc_supply_extra",supply_args,tac=arw([])),
    exs(["(NIL : List[Value])",values([as_word("t16")])]),rw([l("APPEND"),l("LENGTH"),arith("SUC(0) == 1")]),exs([idx,j,feed_second,"0","0"]+f),
    have("\{width} == \{ew} && \{y} == \{supply_y}",@meson.asm_meson_tac(ths([@pair.thm("PAIR_EQ")]))),
    both([l("APPEND"),l("LENGTH"),arith("SUC(0) == 1"),w("VAL_EQ")]),asimp([])])
  let check = seq([get_fact("enc_supply_cursor",still,tac=arw([])),both(comp),val_words_tac()])
  let load = seq([check,@int.asm_arith_tac])
  let head = seq([check,have("\{idx} < \{supply_limit}",@int.asm_arith_tac),get_fact("enc_supply_header",still,tac=arw([])),
    exs(["\{idx}+1",j,feed_second,"0","0"]+f),both(pair),arw([add])])
  let take = seq([get_fact("enc_unpack_token",nums),arw([9,14,19].map(i=>thm("enc_ushr_const_\{i}"))),val_words_tac()])
  let dist = seq([get_fact("enc_supply_distance",still,tac=arw([])),@logic.subst_only("prev"),take])
  let send = seq([dist,get_fact("enc_write_distance",[c]),exs([idx,j,"false","enc_dbits(\{c})",nums[3]]+f),
    both(pair),val_words_tac(),arw([@wasm.thm("wasm_bool")])])
  let exit = seq([check,get_fact("enc_supply_nil",still,tac=ar),
    get_fact("enc_backlog_end",backlog_args,tac=arw([])),@logic.subst_only("prefix"),@logic.subst_only("n"),@logic.subst_only("x"),arw([])])
  let command = (last : Bool)=>seq([check,have("\{j} <= \{count}",@int.asm_arith_tac),
    get_fact("enc_supply_symbol",still,tac=arw([])),exs(f+nums),
    have(if last {"\{j} == \{count}"} else {"!(\{j} == \{count})"},@int.asm_arith_tac),
    @tactics.pop_assum(t=>both([t]+pair)),val_words_tac(),arw([@wasm.thm("wasm_bool")])])
  let sym = seq([take,exs([idx,"\{j}+1","\{a} > 256","enc_lbits(\{a})",nums[1],width,y]),
    @logic.use_eqs(t=>@basics.is_eq(t) && (@logic.head_name(@equal.lhs(t)) catch { _ => "" }) == "word_and" && (@logic.head_name(@kernel.rand(@equal.lhs(t))) catch { _ => "" }) == "word"),
    both(comp+[l("LENGTH")]),val_words_tac(),arw([add])])
  let long = seq([sym,get_fact("enc_write_length",[a]),arw([])])
  let short = seq([sym,have("enc_lbits(\{a}) == 0",seq([arw([thm("enc_lbits")]),@class.cond_cases_tac,@int.asm_arith_tac])),
    @tactics.pop_assum(t=>both([t])),arw([])])
  let nxt = ["(idx' : Num)","(j' : Num)","(second' : Bool)","(ew' : Num)","(ey' : Num)"]
  let unpack = seq([get_fact("enc_cell_unpack",[width,y],tac=arw([])),exs(nxt+[width,y]),both([l("LENGTH")]),arw([])])
  let n = packet_n
  let x = packet_x
  let next = "\{x}+EXP(2,\{n})*\{y}"
  let push = seq([get_fact("enc_append_i32",[n,width,x,y],tac=ar),
    get_fact("append_bits_bound",[n,width,x,y],tac=ar),
    exs([prefix_bytes,"\{n}+\{width}",next,feed_tail]+nxt),
    both([thm("enc_backlog_push"),thm("append_bits"),@pair.thm("FST"),add,l("LENGTH")]),arw([]),@int.asm_arith_tac])
  let less = @int.arith_tac
  let checks = [less,extra,seq([gate,arw([])]),load,less,head,load,seq([dist,arw([])]),less,send,less,exit,load,command(false),command(true),
    seq([take,arw([])]),long,short,unpack,less,push]

  fragment("std_select_field",vars,"rp",hold(ready),ops[1:].to_owned(),done,"CONS(\{done},CONS(\{dec},labs))",checks,
    afters=[writer_selected(0),idle(normal),writer_selected(1),idle(nohead),idle(nodist),writer_selected(2)],
    rules=writer_reads+["enc_select"]+@logic.step_rules)
}

// Describe a pending flush by its eventual visible prefix and the
// bits left for the next field. One full byte leaves that description
// invariant and reduces the number of pending bytes by exactly one.

///|
fn fast_reservoir() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let n = "(n : Num)"
  let args = "∀ prefix : \{bs}, ∀ n : Num, ∀ x : Num, ∀ wire : \{bs}, ∀ carry : Num, ∀ rembits : Num, "
  let pending = "enc_pending(prefix,n,x,wire,carry,rembits)"
  let next = "APPEND(prefix,[(word(x) : Word[8])])"
  def("enc_pending","\{pending} == (wire == APPEND(\{prefix_bytes},flush_bytes(DIV(n,8),x)) && "+
    "carry == DIV(x,EXP(2,8*DIV(n,8))) && rembits == MOD(n,8))")
  let reduce8 = lemma("enc_add_byte", "∀ m : Num, DIV(8*1+m,8) == SUC(DIV(m,8)) && MOD(8*1+m,8) == MOD(m,8)",
    seq([asimp([a("DIV_MULT_ADD"),a("MOD_MULT_ADD"),arith("!(8 == 0)")]),@int.arith_tac]))
  let _ = lemma("enc_pending_next",args+"\{pending} && 8 <= n → "+
    "LENGTH(prefix) < LENGTH(wire) && DIV(n-8,8) < DIV(n,8) && "+
    "enc_pending(\{next},n-8,DIV(x,256),wire,carry,rembits)",
    seq([rw([thm("enc_pending")]),gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      have("DIV(\{n},8) == SUC(DIV(n-8,8)) && MOD(n,8) == MOD(n-8,8)",seq([
        have("8*1+(\{n}-8) == n",@int.asm_arith_tac),
        @tactics.mp_tac(@bool.ispec(tm("\{n}-8"),reduce8)),arw([])])),
      @logic.split_conjs(),arw([l("LENGTH_APPEND"),l("LENGTH"),thm("flush_bytes_length"),@equal.gsym(l("APPEND_ASSOC")),
        l("APPEND"),thm("flush_bytes"),a("DIV_DIV"),arith("∀ j : Num, 8*SUC(j) == 8+8*j"),a("EXP_ADD")]),
      calc(),rw([]),@int.asm_arith_tac]))
  let _ = lemma("enc_pending_last",args+"\{pending} && n < 8 → prefix == wire && x == carry && n == rembits",
    seq([rw([thm("enc_pending")]),strip(),
      asimp([a("DIV_LT"),a("MOD_LT"),thm("flush_bytes"),l("APPEND_NIL"),a("MULT_CLAUSES"),a("EXP"),a("DIV_1")])]))
  drain_loop(false)
}

///|
fn drain_loop(future : Bool, dynamic~ : Bool = false) -> Unit raise {
  let n = packet_n
  let x = packet_x
  let wire = wire_bytes
  let l = @lists.thm
  let div8 = (v : String)=>@tactics.mp_tac(@bool.ispecl(@list.List([tm(v),tm("8")]),@arith.thm("DIVISION")))
  let name = (if dynamic {"std"} else {"fast"}) + (if future {"_field_drain"} else {"_reservoir"})
  let pending = if future {backlog} else {"enc_pending(prefix,n,x,wire,carry,rembits)"}
  let lc = Array::makei(if dynamic {18} else {37},i=>"v\{i}")
  let (ptr,bits,hold) = if dynamic { (4,7,8) } else { (10,11,14) }
  lc[ptr] = "word_add(dst,word(\{pos}))"
  lc[bits] = "word(n)"
  lc[hold] = "word(x)"
  let vars = (if future {"∀ fields : \{fast_fields_ty}, "} else {""})+"∀ wire : \{bs}, ∀ carry : Num, ∀ rembits : Num, ∀ dst : Word[32], ∀ buf : \{bs}, "+
    "∀ r : Num, ∀ rp : \{sassn}, "+fast_regs(lc)
  let req = "\{dest_bounds} && LENGTH(wire) <= \{cap} && n <= 25 && x < EXP(2,n)"
  let mem = (p : String)=>stars([output(p)],frame)
  let state = (cond : String)=>state_lambda+"vs == NIL && (∃ prefix : \{bs}, ∃ n : Num, ∃ x : Num, "+
    "\{req} && \{pending} && (\{cond}) && lc == \{values(lc)} && \{mem(prefix_bytes)}(h))"
  let enter = state("DIV(n,8) == r")
  let dec = state("DIV(n,8) < r")
  let init = state("true")
  let drained = state("n < 8")
  lc[ptr] = "word_add(dst,word(LENGTH(wire)))"
  lc[bits] = "word(rembits)"
  lc[hold] = "word(carry)"
  let done = if future {drained} else {join_state(lc,"rembits < 8 && carry < EXP(2,rembits)",mem(wire))}
  let params = [prefix_bytes,n,x,wire,"(carry : Num)","(rembits : Num)"]
  let test_ = seq([both([thm("val_ult"),thm("wasm_bool_zero")]),val_words_tac()])
  let step = if future {
    seq([test_,get_fact("enc_backlog_drain",backlog_args,tac=seq([arw([]),@int.asm_arith_tac])),
      have("DIV(\{n}-8,8) < DIV(n,8)",seq([div8(n),div8("\{n}-8"),@int.asm_arith_tac]))])
  } else {seq([test_,get_fact("enc_pending_next",params,tac=seq([arw([]),@int.asm_arith_tac]))])}
  let put = seq([step,get_fact("enc_dest",[dst,pos]),arw([]),@int.asm_arith_tac])
  let advance = seq([step,get_fact("enc_drain_i32",[n,x],tac=seq([arw([]),@int.asm_arith_tac])),
    get_fact("enc_sub",[n,"8"]),exs(["APPEND(\{prefix_bytes},[(word(\{x}) : Word[8])])","\{n}-8","DIV(\{x},256)"]),
    take_star(),arw([@equal.gsym(@words.thm("WORD_ADD_ASSOC")),@equal.gsym(@words.thm("WORD_ADD")),
      l("LENGTH_APPEND"),l("LENGTH"),arith("SUC(0) == 1")]),@tactics.disch_tac,arw([]),@int.asm_arith_tac])
  let stop = if future {seq([test_,exs([prefix_bytes,n,x]),arw([])])} else {seq([test_,get_fact("enc_pending_last",params,tac=arw([])),subst_vars(),arw([])])}
  let ops = if dynamic {
    @basics.dest_list(@kernel.rand(std_writer_ops()[0])).to_array()
  } else {
    field_ops("local.get 11\ni32.const 8\ni32.lt_u",22)
  }
  let body = fragment(name+"_body",vars,"rp",enter,ops,done,"CONS(\{dec},labs)",
    [put,@int.arith_tac,advance,stop],rules=["enc_put"]+@logic.step_rules)
  let project = seq([strip(),arw([]),exs(["DIV(\{n},8)"]),@tactics.conj_tac,
    @tactics.first(@list.List([solve(seq([div8(n),@int.asm_arith_tac])),seq([exs([prefix_bytes,n,x]),arw([])])]))])
  let result = body.ranked(name,"r","3",init,project,project)
  @logic.record("enc_"+name+"_bound",@bool.gen_all(@bool.disch_all(result.term)),kind="lemma")
}

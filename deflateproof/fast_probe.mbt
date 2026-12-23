// Load a three-byte key only after testing the input remainder. The
// hash table contains unconstrained words, even in a colliding bucket.

///|
fn probe_rules() -> Unit raise {
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let j = "(j : Word[32])"
  let al = "(al : Num)"
  let fr = region(stars([fast_spans[0]],frame))
  for (name,rule,extra) in [("enc_probe16","enc_load16",[]),("enc_probe8","st_load_byte_offset",["(off : Num)"])] {
    let base = @equal.beta_rule(at(rule,[v,lc,src,xs,fr,j,al]+extra))
    let focus = @equal.once_depth_conv(@logic.focus_region(1))
    let view = @equal.conv_rule(@equal.rand_conv(@equal.thenc(@equal.rator_conv(focus),@equal.rand_conv(focus))),base)
    @logic.record(name,@bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(view)))
  }
  let regs = search_regs()
  let vars = fast_span_vars+"∀ heads : Word[32], ∀ slots : \{word_list}, ∀ i : Num, ∀ rp : \{sassn}, "+fast_regs(regs)
  let mem = (ws : String)=>stars(fast_spans+[heads_view(ws)],frame)
  let req = "\{fast_bounds} && i < \{chunk} && val(heads)+65536 <= 4294967296 && LENGTH(slots) == 16384"
  let pre = join_state(regs,req,mem(fast_slots))
  regs[26] = "word(\{chunk}-i)"
  let short = search_exit()
  regs[12] = "key"
  regs[18] = "word(\{fast_hlen}+i)"
  regs[23] = "raw"
  regs[31] = "addr"
  let ok = state_lambda+"vs == NIL && (∃ updated : \{word_list}, ∃ key : Word[32], ∃ raw : Word[32], ∃ addr : Word[32], "+
    "\{search_req} && 3 <= \{chunk}-i && \{fast_hlen}+i < 65536 && lc == \{values(regs)} && \{mem("updated")}(h))"
  let check = seq([get_fact("enc_sub",[chunk,scan_i]),@tactics.pop_assum(t=>both([t,thm("val_ult"),thm("wasm_bool_zero")])),val_words_tac()])
  let bail = seq([check,exs([fast_slots,"0"]),arw([thm("enc_empty_stack"),@arith.thm("ADD_CLAUSES")]),calc(),arw([]),@int.asm_arith_tac])
  let read = seq([check,arw([]),@int.asm_arith_tac])
  let next = seq([check,
    g=>{
      for (_,a) in g.0 {
        if @logic.head_name(@kernel.concl(a)) == "star" {
          let table = @basics.find_term(t=>@logic.args_of(t,"list_update",3) is Some(_),@kernel.concl(a))
          return @tactics.exists_tac(table)(g)
        }
      }
      raise Failure("missing candidate update")
    },take_star(),rw([@equal.gsym(@words.thm("WORD_ADD")),thm("enc_update_length")]),
    @tactics.disch_tac,arw([]),@int.asm_arith_tac])
  let ops = field_ops("local.get 3\nlocal.get 9\ni32.sub\nlocal.tee 26",35)
  let probe = fragment("fast_probe",vars,"rp",pre,ops,ok,"CONS(\{short},labs)",
    [@int.arith_tac,bail,read,read,next],rules=["enc_probe16","enc_probe8","enc_heads_load","enc_heads_store"]+store_rules)
  @logic.record("enc_fast_probe_bound",@bool.gen_all(@bool.disch_all(probe.term)),kind="theorem")
  search_link(probe,ok,regs)
}

///|
fn literal_arm() -> Unit raise {
  let w = @words.thm
  let b = "(b : Word[8])"
  let n = "val(\{b})"
  let cost = lemma("enc_literal_price","∀ b : Word[8], "+
    "word_add(wasm_bool(word_uge((word_zx(b) : Word[32]),word(144))),word(8)) == word(enc_token_cost(EmitByte(b)))",
    seq([gen(),@tactics.assume_tac(at("val_byte_bound",[b])),rw([thm("enc_literal_cost"),thm("fixed_width"),thm("val_uge")]),
      asimp([w("VAL_WORD_ZX"),w("DIMINDEX_8"),w("DIMINDEX_32"),arith("8 <= 32")]),val_words_tac(),
      rw([arith("∀ j : Num, (j >= 144) == !(j < 144)")]),@class.asm_cases_tac(tm("\{n} < 144")),
      arw([@wasm.thm("wasm_bool"),@equal.gsym(w("WORD_ADD"))]),calc(),rw([])]))
  let lc = Array::makei(37,j=>"v\{j}")
  lc[10] = "word_add(src,word(i))"
  lc[17] = "word(enc_price(ts))"
  let mem = stars(["pts(val(\{src}),\{xs})"],frame)
  let vars = scan_vars+"∀ src : Word[32], ∀ rp : \{sassn}, "+fast_regs(lc)
  let req = "\{scan} && i < LENGTH(xs) && LENGTH(xs) <= 32768 && val(src)+LENGTH(xs) <= 4294967296"
  let before = join_state(lc,req,mem)
  let token = "EmitByte(EL(\{scan_i},\{xs}))"
  lc[15] = "word(1)"
  lc[19] = "enc_token_word(\{token})"
  let total = "word_add(word(enc_price(ts)),word(enc_token_cost(\{token})))"
  let after = join_state(lc,"enc_scan(hist,xs,i+1,APPEND(ts,[\{token}]))",mem).replace_all(old="vs == NIL",new="vs == \{values([total])}")
  let done = seq([get_fact("enc_scan_literal",scan_args,tac=arw([])),val_words_tac(),
    arw([cost,thm("enc_token_word"),@arith.thm("ADD_CLAUSES")])])
  let arm = fragment("fast_literal",vars,"rp",before,
    field_ops("i32.const 1\nlocal.set 15\nlocal.get 17\nlocal.get 10",11),after,"labs",
    [seq([val_words_tac(),@int.asm_arith_tac]),done])
  @logic.record("enc_fast_literal_bound",@bool.gen_all(@bool.disch_all(arm.term)),kind="lemma")
}

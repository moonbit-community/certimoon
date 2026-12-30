// Build the predecessors in increasing window order. Tokens need not
// be known yet. Each position keeps the same predecessor it would see
// immediately before insertion in an online scan.

///|
let chain_seed_temps : Array[Int] = [9,10,11,25]

///|
fn chain_witness(name : String,arity : Int) -> @tactics.Tactic {
  g=>{
    for (_,a) in g.0 {
      if @logic.head_name(@kernel.concl(a)) == "star" {
        let value = @basics.find_term(t=>@logic.args_of(t,name,arity) is Some(_),@kernel.concl(a))
        return @tactics.exists_tac(value)(g)
      }
    }
    raise Failure("missing "+name)
  }
}

///|
fn chain_seed() -> Fragment raise {
  let lc = chain_registers()
  lc[5] = "word(i)"
  lc[23] = "prev"
  lc[28] = "heads"
  for j in chain_seed_temps {lc[j]="t\{j}"}
  let args = fast_span_vars+"∀ heads : Word[32], ∀ prev : Word[32], ∀ r : Num, ∀ rp : \{sassn}, "+fast_regs(lc)
  let mem = stars(fast_spans+[heads_view(fast_slots),chain_mem],frame)
  let req = "\{seed_ready} && \{chain_bounds}"
  let temps = chain_seed_temps.map(j=>"∃ t\{j} : Word[32], ").join("")
  let total = "(\{fast_hlen}+\{chunk})"
  let state = (extra : String)=>state_lambda+"vs == NIL && (∃ i : Num, ∃ slots : \{word_list}, ∃ data : \{bs}, "+temps+
    "\{req} && i <= \{total} && (\{extra}) && lc == \{values(lc)} && \{mem}(h))"
  let pre = state("\{total}-i == r")
  let dec = state("\{total}-i < r")
  let post = state("true")
  let joined = state_lambda+"(∃ i : Num, ∃ slots : \{word_list}, ∃ data : \{bs}, "+temps+"∃ xv : Word[32], "+
    "\{req} && i+3 <= \{total} && \{total}-i == r && "+
    "vs == \{values(["word_add(prev,word_jshl(word(i),word(1)))","heads","xv"])} && lc == \{values(lc)} && \{mem}(h))"
  let w = @words.thm
  let test_ = seq([both([thm("val_ugt"),thm("val_ule"),thm("wasm_bool_zero"),thm("zand_bool"),@equal.gsym(w("WORD_ADD"))]),val_words_tac()])
  let src_read = seq([test_,
    have("val(word_sub((word((i : Num)) : Word[32]),word(\{fast_hlen}))) == i-\{fast_hlen}",
      seq([@tactics.mp_tac(at("enc_sub",[scan_i,fast_hlen])),
        @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,seq([@tactics.disch_tac,arw([]),val_words_tac()])]))])),
    arw([]),@int.asm_arith_tac])
  let join_ok = seq([test_,exs([scan_i,fast_slots,chain_data]),arw([]),@int.asm_arith_tac])
  let read = seq([test_,arw([]),@int.asm_arith_tac])
  let i1 = "(i' : Num)"
  let index = seq([get_fact("enc_chain_index",[i1]),arw([]),@int.asm_arith_tac])
  let next = seq([get_fact("enc_chain_index",[i1]),exs(["\{i1}+1"]),
    chain_witness("list_update",3),chain_witness("enc_set_link",3),
    asimp([thm("enc_update_length"),thm("enc_set_link_size")]),arw([@equal.gsym(w("WORD_ADD"))]),@int.asm_arith_tac])
  let finish = seq([test_,exs([scan_i,fast_slots,chain_data]),arw([])])
  let ops = chain_body(chain_ops()[15])
  let body = fragment("chain_seed_body",args,"rp",pre,ops,post,"CONS(\{dec},labs)",
    [src_read,join_ok,read,join_ok,read,read,read,join_ok,index,@int.arith_tac,next,finish],
    afters=[joined],
    rules=["enc_src_load32","enc_hist_load32","enc_chain_first","enc_seed_byte","enc_heads_load","enc_chain_store","enc_heads_store"]+store_rules)
  let project = seq([strip(),arw([]),exs(["\{total}-\{scan_i}"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([@int.asm_arith_tac,
      seq([exs([scan_i,fast_slots,chain_data]+chain_seed_temps.map(j=>as_word("t\{j}"))),arw([])])]))])
  let looped = body.ranked("chain_seed","r",total,post,project,project)
  std_record_bound("chain_seed",looped)
  looped
}

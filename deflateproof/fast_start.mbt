// With fewer than three source bytes the hash table need never be
// initialized. Both paths start scanning with zero tokens and cost ten.

///|
fn checked_fragment(name : String) -> Fragment raise {
  {safe:@bool.spec_all(thm(name)),term:@bool.undisch(@bool.spec_all(thm(name+"_bound")))}
}

///|
let seed_ready : String = "\{fast_bounds} && val(\{fast_heads})+65536 <= 4294967296 && LENGTH(\{fast_slots}) == 16384"

///|
fn seed_registers() -> Array[String] {
  let lc = search_regs()
  lc[9] = zero
  lc[10] = "v10"
  lc[15] = "v15"
  lc
}

///|
let seeded_temps : Array[Int] = [9,10,12,18,31]

///|
fn after_seed(cond : String,mem : String,lc : Array[String]) -> String {
  let regs = lc.copy()
  for j in seeded_temps { regs[j] = "t\{j}" }
  state_lambda+"vs == NIL && (∃ slots : \{word_list}, "+seeded_temps.map(j=>"∃ t\{j} : Word[32], ").join("")+
    "\{seed_ready} && (\{cond}) && lc == \{values(regs)} && \{mem}(h))"
}

///|
fn seed_conditional() -> Fragment raise {
  let lc = seed_registers()
  let mem = stars(fast_spans+[heads_view(fast_slots)],frame)
  let exact = "st(NIL,\{values(lc)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{seed_ready}) && \{mem}(h))"
  let q = after_seed("true",mem,lc)
  let labs = "CONS(\{q},(labs : List[\{sassn}]))"
  let seed = checked_fragment("enc_fast_seeded").subst([("(labs : List[\{sassn}])",labs)])
  let yes = seed.post(q,seq([strip(),arw([]),exs(["(slots : \{word_list})",as_word("word(\{fast_hlen})")]+
    seeded_temps[1:].to_owned().map(j=>as_word("tmp\{j}"))),arw([])]))
  let live = seq([both([thm("st"),thm("wasm_bool_zero")]),strip(),arw([]),@int.asm_arith_tac])
  let skip = seq([rw([thm("st")]),strip(),arw([]),exs([fast_slots]+seeded_temps.map(j=>as_word(lc[j]))),arw([])])
  guarded_if(yes,yes.skip(),exact,"wasm_bool(\{chunk} >= 3)",live,skip)
}

///|
fn scan_start(run : Fragment) -> Unit raise {
  let seed = seed_conditional()
  let arm = fast_scan_arm()
  let lc = seed_registers()
  lc[8] = "work"
  lc[33] = "tp"
  lc[17] = "word(10)"
  lc[20] = zero
  let vars = fast_span_vars+"∀ heads : Word[32], ∀ slots : \{word_list}, ∀ tp : Word[32], ∀ pool : \{word_list}, "+
    "∀ work : Word[32], ∀ rp : \{sassn}, "+fast_regs(lc)
  let tape = "arr(val(\{fast_tp}),\{fast_pool})"
  let keep = "val(\{fast_tp})+131072 <= 4294967296 && LENGTH(\{fast_pool}) == 32768 && \{fast_tp} == word_add(\{wp},word(64))"
  let req = "\{seed_ready} && \{keep}"
  let mem = stars(fast_spans+[heads_view(fast_slots),tape],frame)
  let before = join_state(lc,req,mem)
  let cut = before.replace_all(old="vs == NIL",new="vs == \{values(["wasm_bool(\{chunk} >= 3)"])}")
  let check = fragment("fast_seed_test",vars,"rp",before,arm[4:7].to_owned(),cut,"labs",
    [seq([arw([thm("val_uge")]),val_words_tac(),arw([])])])
  let q = after_seed(keep,mem,lc)
  let extra = region("(h : \{heap}) => (\{keep}) && star(\{tape},\{frame},h)")
  let norm = [thm("st"),@lists.thm("APPEND"),@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let choose = seed.subst([(as_word("v33"),fast_tp),(as_word("v8"),wp),(as_word("v17"),as_word("word(10)")),(as_word("v20"),as_word(zero)),("(fp : \{rty})",extra)])
  let enter = seq([rw(norm),strip(),arw([])])
  let exit = seq([rw(norm),strip(),@logic.subst_only("tp"),arw([]),exs([fast_slots]+seeded_temps.map(j=>as_word("t\{j}"))),arw([])])
  let branch = choose.pre(tm(cut),enter).post(q,exit)
  let prepare = greedy_state("true").replace_all(old=as_word("v8"),new=wp)
  let neg = @words.word_rule(tm("word_sub(\{wp},(k : Word[32])) == word_add(work,word_neg(k))"))
  let address = @tactics.prove(tm("word_sub(\{wp},word(4294967232)) == word_add(work,word(64))"),
    seq([rw([@bool.gen_all(neg)]),@tactics.conv_tac(@words.word_reduce_conv),rw([])]))
  let clear = seq([exs(["0","(NIL : \{token_list})",fast_pool,fast_slots]),
    arw([address,thm("enc_scan_init"),thm("enc_price_nil"),@lists.thm("MAP"),@lists.thm("APPEND"),
      @lists.thm("LENGTH"),@arith.thm("ADD_CLAUSES")])])
  let init = fragment("fast_scan_init",vars,"rp",q,arm[8:10].to_owned(),prepare,"labs",[clear])
  let scanning = run.subst([(as_word("v8"),wp)])
  let full = check.then_(branch).then_(init).then_(scanning)
  let extracted = @basics.dest_list(@logic.triple_l_terms(@kernel.concl(full.safe)).1).to_array()
  guard extracted.length() == 7 && extracted.mapi((j,op)=>@basics.aconv(op,arm[4+j])).iter().all(b=>b) else {
    raise Failure("tokenizer does not match the release instructions")
  }
  @logic.record("enc_fast_scan",@bool.gen_all(full.safe),kind="theorem")
  @logic.record("enc_fast_scan_bound",@bool.gen_all(@bool.disch_all(full.term)),kind="theorem")
}

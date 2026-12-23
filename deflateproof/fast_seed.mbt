// The seeding loop may compute a wrapped pointer into the second span.
// The binary adds the byte index before dereferencing it. Prove this
// identity modulo 2^32, then use the ordinary two-span read rule.

///|
let fast_hist = "(hist : \{bs})"

///|
let fast_hlen = "LENGTH(\{fast_hist})"

///|
let fast_bounds = "\{fast_hlen} <= 32768 && \{chunk} <= 32768 && val(\{hp})+\{fast_hlen} <= 4294967296 && val(\{src})+\{chunk} <= 4294967296"

///|
let fast_spans : Array[String] = ["pts(val(\{hp}),\{fast_hist})","pts(val(\{src}),\{xs})"]

///|
let fast_span_vars = "∀ hp : Word[32], ∀ hist : \{bs}, ∀ src : Word[32], ∀ xs : \{bs}, "

///|
let word_list = "List[Word[32]]"

///|
fn fast_arm() -> Array[@kernel.Term] raise {
  let ops = @basics.dest_list(@wasm.code_of_wat(role("basic_block").wat)).to_array()
  @basics.dest_list(@basics.strip_comb(ops[1]).1.to_array()[1]).to_array()
}

///|
fn fast_scan_arm() -> Array[@kernel.Term] raise {
  @basics.dest_list(@basics.strip_comb(fast_arm()[15]).1.to_array()[2]).to_array()
}

///|
fn seed_rules() -> Unit raise {
  let w = @words.thm
  let add = @words.word_rule(tm("word_add(word_add(\{hp},(i : Word[32])),(k : Word[32])) == word_add(word_add(i,k),hp)"))
  let l = @lists.thm
  let i = "(i : Word[32])"
  let k = "(k : Word[32])"
  let j = "word_add(\{i},\{k})"
  let past = "word_add(hp,i)"
  let next = "word_add(src,word_sub(i,word(LENGTH(hist))))"
  let choose = "(wasm_bool(word_ult(\{j},word(LENGTH(hist)))) == word(0))"
  let ptr = "word_add(if \{choose} { \{next} } else { \{past} },k)"
  let mem = region(stars(fast_spans,frame))
  let read = "word_zx(EL(val(\{j}),APPEND(hist,xs)))"
  let sub = @bool.gen_all(@words.word_rule(tm(
    "word_add(word_add((p : Word[32]),word_sub(\{i},(n : Word[32]))),\{k}) == word_add(p,word_sub(\{j},n))")))
  let _ = lemma("enc_seed_byte","∀ v : List[Value], ∀ l : List[Value], "+fast_span_vars+
    "∀ fp : \{rty}, ∀ i : Word[32], ∀ k : Word[32], ∀ al : Num, "+
    "\{fast_bounds} && val(\{j}) < LENGTH(hist)+LENGTH(xs) → "+
    "sl_triple(st(APPEND(v,\{values([ptr])}),l,\{mem}),[Load(T_i32,SOME((Tp_i8,U)),al,0)],st(APPEND(v,\{values([read])}),l,\{mem}))",
    seq([strip(),@tactics.mp_tac(at("enc_window_load",["(v : List[Value])","(l : List[Value])",hp,fast_hist,src,xs,"(fp : \{rty})",j,"(al : Num)"])),
      arw([thm("wasm_bool_zero"),thm("val_ugt"),thm("val_ult"),arith("∀ a : Num, ∀ b : Num, (a > b) == (b < a)")]),
      @class.cond_cases_tac,arw([sub]),@tactics.subst1_tac(add),rw([])]))
  let _ = lemma("enc_update_length","∀ a : \{word_list}, ∀ n : Num, ∀ x : Word[32], "+
    "LENGTH(list_update(a,n,x)) == LENGTH(a)",
    seq([@lists.list_induct_tac,@nums.induct_tac,arw([l("LENGTH"),@wasm.thm("list_update")])]))
  let z = "(word(0) : Word[8])"
  let _ = lemma("enc_zero_heads","∀ n : Num, words_bytes(REPLICATE(n,word(0))) == REPLICATE(4*n,\{z})",
    seq([@nums.induct_tac,arw([l("REPLICATE"),thm("words_bytes"),thm("enc_serial"),w("VAL_WORD_0"),
      arith("∀ n : Num, 4*SUC(n) == SUC(SUC(SUC(SUC(4*n))))"),arith("4*0 == 0"),l("APPEND")]),calc(),rw([])]))
}

///|
let fast_heads = "(heads : Word[32])"

///|
let fast_slots = "(slots : \{word_list})"

///|
fn heads_view(words : String) -> String {
  "arr(val(\{fast_heads}),\{words})"
}

///|
fn head_rules() -> Unit raise {
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let x = "(x : Word[32])"
  let j = "word_jushr(\{x},word(18))"
  let address = "word_add(\{fast_heads},word_jshl(\{j},word(2)))"
  let mem = (ws : String)=>region(stars(fast_spans+[heads_view(ws)],frame))
  let vars = "∀ v : List[Value], ∀ l : List[Value], "+fast_span_vars+
    "∀ heads : Word[32], ∀ slots : \{word_list}, ∀ fp : \{rty}, ∀ x : Word[32], "
  let zeroes = "REPLICATE(16384,(word(0) : Word[32]))"
  let fill = @equal.beta_rule(at("st_memory_fill_nonempty",[
    fast_heads,as_word("word(0)"),as_word("word(65536)"),v,lc,"words_bytes(\{fast_slots})",region(stars(fast_spans,frame))]))
  let _ = lemma("enc_clear_heads", "∀ v : List[Value], ∀ l : List[Value], "+fast_span_vars+
    "∀ heads : Word[32], ∀ slots : \{word_list}, ∀ fp : \{rty}, "+
    "val(heads)+65536 <= 4294967296 && LENGTH(slots) == 16384 → "+
    "sl_triple(st(APPEND(v,\{values([fast_heads,zero,"word(65536)"])}),l,\{mem(fast_slots)}),[Memory_fill],st(v,l,\{mem(zeroes)}))",
    seq([strip(),@tactics.mp_tac(fill),
      arw([thm("arr"),thm("enc_zero_heads"),thm("length_words_bytes"),@words.thm("word_zx"),@words.thm("VAL_WORD_0"),
        @class.thm("ETA_AX")]+star_rules()),val_words_tac(),calc(),arw(star_rules())]))
  for write in [false,true] {
    let extra = if write {["(data : Word[32])"]} else {[]}
    let rule = if write {"store"} else {"load"}
    let src_stack = "APPEND(v,\{values([address]+extra)})"
    let dst_stack = if write {"v"} else {"APPEND(v,\{values(["EL(val(\{j}),slots)"])})"}
    let out = if write {"list_update(slots,val(\{j}),data)"} else {"slots"}
    let op = if write {"Store"} else {"Load"}
    let body = @equal.beta_rule(at("st_arr_"+rule+"_offset",
      [v,lc,fast_heads,fast_slots,region(stars(fast_spans,frame)),j,"0","0"]+extra))
    let _ = lemma("enc_heads_"+rule,vars+(if write {"∀ data : Word[32], "} else {""})+
      "val(heads)+65536 <= 4294967296 && LENGTH(slots) == 16384 → "+
      "sl_triple(st(\{src_stack},l,\{mem(fast_slots)}),[\{op}(T_i32,NONE,0,0)],st(\{dst_stack},l,\{mem(out)}))",
      seq([strip(),@tactics.mp_tac(body),@tactics.assume_tac(at("enc_hash_width",[x])),
        arw([@class.thm("ETA_AX")]+star_rules()),calc(),arw([@arith.thm("ADD_CLAUSES")]+star_rules())]))
  }
}

///|
fn seed_loop() -> Fragment raise {
  let lc = Array::makei(37,i=>"v\{i}")
  lc[0] = "hp"
  lc[1] = "word(LENGTH(hist))"
  lc[2] = "src"
  lc[3] = "word(LENGTH(xs))"
  lc[9] = "word(i)"
  lc[30] = "heads"
  let temp = [10,12,18,31].map(i=>"tmp\{i}")
  for i,j in [10,12,18,31] { lc[j] = temp[i] }
  let args = fast_span_vars+"∀ heads : Word[32], ∀ r : Num, ∀ rp : \{sassn}, "+fast_regs(lc)
  let mem = stars(fast_spans+[heads_view(fast_slots)],frame)
  let req = "\{fast_bounds} && 3 <= \{chunk} && val(heads)+65536 <= 4294967296 && LENGTH(slots) == 16384"
  let temps = temp.map(t=>"∃ \{t} : Word[32], ").join("")
  let state = (extra : String)=> state_lambda+"vs == NIL && (∃ i : Num, ∃ slots : \{word_list}, "+temps+
    "\{req} && i <= LENGTH(hist) && (\{extra}) && lc == \{values(lc)} && \{mem}(h))"
  let pre = state("LENGTH(hist)-i == r")
  let dec = state("LENGTH(hist)-i < r")
  let post = state("i == LENGTH(hist)")
  let test_ = seq([both([thm("val_ule"),thm("wasm_bool_zero"),@equal.gsym(@words.thm("WORD_ADD"))]),val_words_tac()])
  let read = seq([test_,arw([]),@int.asm_arith_tac])
  let i = "(i : Num)"
  let next = seq([test_,exs(["\{i}+1"]),
    g=>{
      for (_,a) in g.0 {
        if @logic.head_name(@kernel.concl(a)) == "star" {
          let table = @basics.find_term(t=>@logic.args_of(t,"list_update",3) is Some(_),@kernel.concl(a))
          return @tactics.exists_tac(table)(g)
        }
      }
      raise Failure("missing hash store")
    },arw([thm("enc_update_length")]),@int.asm_arith_tac])
  let finish = seq([test_,exs([fast_slots]),have("\{i} == \{fast_hlen}",@int.asm_arith_tac),arw([@arith.thm("LE_REFL")])])
  let arm = fast_scan_arm()
  let seed = @basics.dest_list(@basics.strip_comb(arm[7]).1.to_array()[1]).to_array()
  let ops = @basics.dest_list(@kernel.rand(seed[4])).to_array()
  let body = fragment("fast_seed_body",args,"rp",pre,ops,post,"CONS(\{dec},labs)",
    [read,read,read,@int.arith_tac,next,finish],rules=["enc_seed_byte","enc_heads_store"]+store_rules)
  let project = seq([strip(),arw([]),exs(["\{fast_hlen}-\{i}"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([@int.asm_arith_tac,
      seq([exs([i,fast_slots]+temp.map(as_word)),arw([])])]))])
  let ready = state("true")
  let looped = body.ranked("fast_seed","r",fast_hlen,ready,project,project)
  let initial = lc.copy()
  initial[9] = zero
  for j in [10,12,18,31] { initial[j] = "v\{j}" }
  let params = fast_span_vars+"∀ heads : Word[32], ∀ slots : \{word_list}, ∀ rp : \{sassn}, "+fast_regs(initial)
  let fill = fragment("fast_clear",params,"rp",join_state(initial,req,mem),
    seed[:4].to_owned(),ready,"labs",[seq([exs(["0","REPLICATE(16384,(word(0) : Word[32]))"]),
      arw([@lists.thm("LENGTH_REPLICATE")]),@int.arith_tac])],rules=["enc_clear_heads"]+store_rules)
  let run = fill.then_(looped)
  @logic.record("enc_fast_seeded",@bool.gen_all(run.safe),kind="theorem")
  @logic.record("enc_fast_seeded_bound",@bool.gen_all(@bool.disch_all(run.term)),kind="theorem")
  run
}

// sort_leaves uses byte offsets into its private queue. At an insertion
// cursor of 4*i, the predecessor and the writable slot are i-1 and i.
// Nothing in the memory or termination argument depends on the weights.

///|
fn std_queue_rules() -> Unit raise {
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let q = as_word("queue")
  let i = "(i : Num)"
  let mem = (ws : String)=>region(stars(["arr(val(\{q}),\{ws})"],frame))
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ queue : Word[32], ∀ i : Num, "+
    "∀ slots : \{word_list}, ∀ fp : \{rty}, "
  for write in [false,true] {
    let extra = if write {["(data : Word[32])"]} else {[]}
    let rule = if write {"store"} else {"load"}
    let op = if write {"Store"} else {"Load"}
    let j = if write {i} else {"(\{i}-1)"}
    let offset = if write {"word(4*\{i})"} else {"word_sub(word(4*\{i}),word(4))"}
    let addr = "word_add(\{q},\{offset})"
    let src_stack = "APPEND(v,\{values([addr]+extra)})"
    let dst_stack = if write {"v"} else {"APPEND(v,\{values(["EL(\{j},slots)"])})"}
    let output = if write {"list_update(slots,i,data)"} else {"slots"}
    let step = @equal.beta_rule(at("st_arr_"+rule+"_offset",
      [v,lc,q,fast_slots,"(fp : \{rty})",as_word("word(\{j})"),"0","0"]+extra))
    let more = if write {[]}
      else {[get_fact("enc_sub",["4*\{i}","4"]),have("4*(\{i}-1) == 4*i-4",@int.asm_arith_tac)]}
    let _ = lemma("enc_queue_"+rule,vars+(if write {"∀ data : Word[32], "} else {""})+
      "val(queue)+4*LENGTH(slots) <= 4294967296 && LENGTH(slots) <= 286 && i < LENGTH(slots)"+(if write {""} else {" && 0 < i"})+" → "+
      "sl_triple(st(\{src_stack},l,\{mem(fast_slots)}),[\{op}(T_i32,NONE,0,0)],st(\{dst_stack},l,\{mem(output)}))",
      seq([strip(),@tactics.mp_tac(step)]+more+[
        arw([@class.thm("ETA_AX"),@words.thm("word_jshl"),@words.thm("VAL_WORD"),@words.thm("DIMINDEX_32")]),
        calc(),arw([@words.thm("WORD_SHL_WORD"),@arith.thm("ADD_CLAUSES")]),calc(),
        have("\{j} < 4294967296",@int.asm_arith_tac),have("\{j} < LENGTH(\{fast_slots})",@int.asm_arith_tac),
        asimp([@arith.thm("MOD_LT")]),arw([])]))
  }
}

///|
fn std_insert() -> Unit raise {
  let outer = @basics.dest_list(@kernel.rand(std_ops("sort_leaves")[0])).to_array()
  let active = @basics.dest_list(@basics.strip_comb(outer[3]).1.to_array()[1]).to_array()
  let ops = @basics.dest_list(@kernel.rand(active[10])).to_array()
  let lc = Array::makei(9,i=>"v\{i}")
  lc[2] = "queue"
  lc[5] = "word(4*i)"
  lc[8] = "tmp"
  let vars = "∀ queue : Word[32], ∀ r : Num, ∀ rp : \{sassn}, "+fast_regs(lc)
  let mem = stars(["arr(val((queue : Word[32])),\{fast_slots})"],frame)
  let req = "val(queue)+1144 <= 4294967296 && LENGTH(slots) == 286 && i < 286"
  let state = (cond : String)=>state_lambda+"vs == NIL && (∃ i : Num, ∃ slots : \{word_list}, ∃ tmp : Word[32], "+
    "\{req} && (\{cond}) && lc == \{values(lc)} && \{mem}(h))"
  let ready = state("true")
  let r = "(r : Num)"
  let test_ = seq([both([thm("wasm_bool_zero"),@equal.gsym(@words.thm("VAL_EQ"))]),val_words_tac()])
  let bound = seq([test_,arw([]),@int.asm_arith_tac])
  let bail = seq([exs([r,fast_slots]),arw([])])
  let old = "EL(\{r}-1,\{fast_slots})"
  let step = seq([test_,get_fact("enc_sub",["4*\{r}","4"]),
    have("4*(\{r}-1) == 4*r-4",@int.asm_arith_tac),
    exs(["\{r}-1","list_update(\{fast_slots},\{r},\{old})"]),
    arw([thm("enc_update_length")]),@int.asm_arith_tac])
  let body = fragment("std_insert_body",vars,"rp",state("i == r"),ops,ready,"CONS(\{state("i < r")},labs)",
    [@int.arith_tac,bail,bound,@int.arith_tac,bail,bound,@int.arith_tac,step],
    rules=["enc_queue_load","enc_queue_store"]+@logic.step_rules)
  let i = "(i : Num)"
  let project = seq([strip(),arw([]),exs([i]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs([i,fast_slots,as_word("tmp")]),arw([])])]))])
  let loop_ = body.ranked("std_insert","r","286",ready,project,project)
  std_record_bound("std_insert",loop_)
}

///|
fn std_rescale() -> Unit raise {
  let outer = @basics.dest_list(@kernel.rand(std_ops("sort_leaves")[0])).to_array()
  let active = @basics.dest_list(@basics.strip_comb(outer[3]).1.to_array()[1]).to_array()
  let ops = @basics.dest_list(@basics.strip_comb(active[1]).1.to_array()[1]).to_array()
  let w = @words.thm
  let lc = Array::makei(9,i=>"v\{i}")
  lc[0] = "freq"
  lc[4] = "word(f)"
  let args = "∀ f : Num, ∀ freq : Word[32], ∀ rp : \{sassn}, "+fast_regs(lc)
  let mem = (v : String)=>stars([cell("freq",0,v)],frame)
  let before = join_state(lc,"0 < f && f <= 32768",mem(lc[4]))
  lc[4] = "word(DIV(f+1,2))"
  let after = join_state(lc,"0 < DIV(f+1,2) && DIV(f+1,2) <= 16384",mem(lc[4]))
  let vc = seq([@tactics.mp_tac(@bool.ispecl(@list.List([tm("(f : Num)+1"),tm("2")]),@arith.thm("DIVISION"))),
    rw([arith("!(2 == 0)")]),@tactics.disch_tac,
    have("0 < DIV((f : Num)+1,2) && DIV(f+1,2) <= 16384",@int.asm_arith_tac),
    take_star(),arw([@equal.gsym(w("WORD_ADD")),w("word_jushr"),w("word_ushr"),w("DIMINDEX_32")]+star_rules()),
    val_words_tac(),calc(),arw([])])
  let proof = fragment("std_rescale",args,"rp",before,ops,after,"labs",[vc])
  std_record_bound("std_rescale",proof)
}

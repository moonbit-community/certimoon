// A hash slot is always a four-byte cell inside the 64 KiB heads region.
// The value read there has no invariant. The candidate checks below must
// suffice even if an adversary supplied the previous entry.

///|
fn fast_hash() -> Unit raise {
  let w = @words.thm
  let a = @arith.thm
  let x = "(x : Word[32])"
  let heads = "(heads : Word[32])"
  let hash = "word_jushr(word_mul(\{x},word(506832829)),word(18))"
  let offset = "word_jshl(\{hash},word(2))"
  let slot = "word_add(\{heads},\{offset})"
  let _ = lemma("enc_hash_width","∀ x : Word[32], val(word_jushr(x,word(18))) < 16384",
    seq([gen(),@tactics.mp_tac(@bool.ispec(tm(x),w("VAL_BOUND"))),
      rw([w("word_jushr"),w("DIMINDEX_32"),w("VAL_WORD_USHR"),w("VAL_WORD")]),
      calc(),asimp([a("RDIV_LT_EQ"),arith("!(262144 == 0)")]),@int.arith_tac]))
  let _ = lemma("enc_hash_address","∀ heads : Word[32], ∀ x : Word[32], val(heads)+65536 <= 4294967296 → "+
    "val(\{slot}) == val(heads)+4*val(\{hash}) && val(\{hash}) < 16384 && val(\{slot})+4 <= val(heads)+65536",
    seq([strip(),@tactics.assume_tac(at("enc_hash_width",["word_mul(\{x},word(506832829))"])),
      have("\{offset} == word(4*val(\{hash}))",seq([
        @tactics.mp_tac(@bool.ispec(tm(hash),w("WORD_VAL"))),
        rw([w("word_jshl"),w("VAL_WORD"),w("DIMINDEX_32")]),calc(),rw([]),
        @tactics.disch_then(t=>@simp.once_rewrite_tac(ths([@equal.gsym(t)]))),
        rw([w("WORD_SHL_WORD"),w("WORD_VAL")]),calc(),rw([])])),
      get_fact("enc_dest",[heads,"4*val(\{hash})"]),arw([]),@int.asm_arith_tac]))
  let lc = Array::makei(37,i=>"v\{i}")
  lc[12] = "x"
  lc[30] = "heads"
  let args = "∀ heads : Word[32], ∀ x : Word[32], ∀ rp : \{sassn}, "+fast_regs(lc)
  let pre = join_state(lc,"val(heads)+65536 <= 4294967296",frame).replace_all(old="vs == NIL",new="vs == \{values([heads,x])}")
  lc[31] = slot
  let post = join_state(lc,"val(\{slot}) == val(heads)+4*val(\{hash}) && val(\{hash}) < 16384 && val(\{slot})+4 <= val(heads)+65536",frame)
    .replace_all(old="vs == NIL",new="vs == \{values([slot])}")
  let marker = "i32.const 506832829\ni32.mul\ni32.const 18\ni32.shr_u\nlocal.tee 31\ni32.const 2\ni32.shl\ni32.add\nlocal.tee 31"
  let address = fragment("fast_hash",args,"rp",pre,field_ops(marker,9),post,"labs",
    [seq([get_fact("enc_hash_address",[heads,x],tac=arw([])),arw([])])])
  @logic.record("enc_fast_hash_bound",@bool.gen_all(@bool.disch_all(address.term)),kind="lemma")
  let regs = Array::makei(37,i=>"v\{i}")
  regs[31] = "p"
  regs[1] = "word(hlen)"
  regs[9] = "word(i)"
  let vars = "∀ p : Word[32], ∀ old : Word[32], ∀ hlen : Num, ∀ i : Num, ∀ rp : \{sassn}, "+fast_regs(regs)
  let req = "hlen <= 32768 && i < 32768"
  let before = join_state(regs,req,stars([cell("p",0,"old")],frame)).replace_all(old="vs == NIL",new="vs == \{values(["p"])}")
  regs[18] = "word(hlen+i)"
  regs[22] = "old"
  let after = join_state(regs,"hlen+i < 65536",stars([cell("p",0,"word(hlen+i+1)")],frame))
  let replace = fragment("fast_replace",vars,"rp",before,field_ops(marker,19)[9:].to_owned(),after,"labs",
    [seq([have("(hlen : Num)+(i : Num) < 65536",@int.asm_arith_tac),take_star(),arw([@equal.gsym(w("WORD_ADD"))]+star_rules()),@int.asm_arith_tac])])
  @logic.record("enc_fast_replace_bound",@bool.gen_all(@bool.disch_all(replace.term)),kind="lemma")
}

///|
fn fast_candidate() -> Unit raise {
  let w = @words.thm
  let lc = Array::makei(37,i=>"v\{i}")
  lc[15] = "word(0)"
  lc[18] = "word(cur)"
  lc[22] = "word(raw)"
  lc[26] = "word(avail)"
  let args = "∀ cur : Num, ∀ raw : Num, ∀ avail : Num, ∀ rp : \{sassn}, "+fast_regs(lc)
  let req = "cur < 65536 && raw < 4294967296 && 3 <= avail && avail <= 32768"
  let before = join_state(lc,req,frame)
  lc[22] = "prev"
  lc[36] = "delta"
  let reject = state_lambda+"vs == NIL && (∃ prev : Word[32], ∃ delta : Word[32], lc == \{values(lc)}) && \{frame}(h)"
  lc[22] = "word(raw-1)"
  lc[36] = "word(cur-(raw-1))"
  lc[26] = "word(if avail >= 258 { 258 } else { avail })"
  let after = join_state(lc,"0 < raw && raw-1 < cur && 1 <= cur-(raw-1) && cur-(raw-1) <= 32768 && "+
    "3 <= (if avail >= 258 { 258 } else { avail }) && (if avail >= 258 { 258 } else { avail }) <= 258 && "+
    "(if avail >= 258 { 258 } else { avail }) <= avail",frame)
  let r = "(raw : Num)"
  let cur = "(cur : Num)"
  let test_ = seq([both([thm("wasm_bool_zero"),thm("val_ule"),thm("val_ugt"),thm("val_uge"),@equal.gsym(w("VAL_EQ"))]),val_words_tac()])
  let use_sub = @tactics.pop_assum(t=>both([t]))
  let done = seq([test_,get_fact("enc_sub",[r,"1"]),use_sub,both([thm("wasm_bool_zero"),thm("val_ule"),thm("val_ugt"),thm("val_uge")]),
    arw([]),val_words_tac(),get_fact("enc_sub",[cur,"\{r}-1"]),use_sub,arw([]),val_words_tac(),@class.cond_cases_tac,arw([]),val_words_tac(),@int.asm_arith_tac])
  let empty = lemma("enc_empty_stack","∃ vs : List[Value], NIL == vs",seq([exs(["(NIL : List[Value])"]),rw([])]))
  let bail = rw([@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(empty)])
  let inst = field_ops("local.get 22\ni32.eqz\nbr_if 0",24)
  let checked = fragment("fast_candidate",args,"rp",before,inst,after,"CONS(\{reject},labs)",[
    @int.arith_tac,bail,@int.arith_tac,bail,@int.arith_tac,bail,done],rules=store_rules)
  @logic.record("enc_fast_candidate_bound",@bool.gen_all(@bool.disch_all(checked.term)),kind="lemma")
}

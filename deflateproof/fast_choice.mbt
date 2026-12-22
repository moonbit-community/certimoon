// The output region, all six control words and the private scratch can
// all remain in the same arbitrary frame through the capacity check.

///|
fn priced_link(choose : @tactics.Tactic) -> Unit raise {
  let w = @words.thm
  let a = @arith.thm
  let lc = Array::makei(37,i=>"v\{i}")
  lc[3] = "word(n)"
  lc[5] = "word(avail)"
  lc[7] = "wasm_bool(last)"
  lc[11] = "word(r)"
  lc[14] = "word(x)"
  lc[17] = "word(b)"
  let vars = "∀ n : Num, ∀ r : Num, ∀ b : Num, ∀ last : Bool, ∀ x : Num, ∀ avail : Num, "+fast_regs(lc)
  let req = "n <= 32768 && r < 8 && b <= 1048586 && x < EXP(2,r) && avail < 4294967296"
  let pre = join_state(lc,req,frame)
  let needed = "FST(fast_cost(last,r,n,b))"
  let fixed_test = "fast_use_fixed(r,n,b)"
  lc[16] = "word(\{needed})"
  lc[17] = "word(r+b)"
  lc[24] = "wasm_bool(\{fixed_test})"
  let cut = join_state(lc,req,frame)
  let ok = "\{req} && \{needed} <= avail"
  let checked = join_state(lc,ok,frame)
  let failed = join_state(lc,"avail < \{needed}",frame).replace_all(old="vs == NIL",new="vs == \{values([full])}")
  let cost = [ "(last : Bool)","(r : Num)","0","1","(n : Num)","(b : Num)" ]
  let bound = lemma("enc_cost_word","∀ n : Num, ∀ r : Num, ∀ b : Num, ∀ last : Bool, "+
    "n <= 32768 && r < 8 → \{needed} < 4294967296",
    seq([strip(),@tactics.mp_tac(at("fast_cost_bound",cost)),@int.asm_arith_tac]))
  let check = seq([@tactics.mp_tac(@bool.ispecl(@list.List([cost[4],cost[1],cost[5],cost[0]].map(tm)),bound)),
    @tactics.thenl(@tactics.ants_tac,@list.List([arw([]),@tactics.disch_tac])),
    both([thm("wasm_bool_zero"),thm("val_ult")]),val_words_tac(),arw([]),@int.asm_arith_tac])
  let ops = field_ops("local.get 17\nlocal.get 3\ni32.const 5",59)
  let price = fragment("fast_decide",vars,failed,pre,ops[:ops.length()-17].to_owned(),checked,"labs",
    [choose,choose,seq([return_value(),check]),check],afters=[cut])
  let x = "(x : Num)"
  let r = "(r : Num)"
  let last = "(last : Bool)"
  let fixed = "(fixed : Bool)"
  let tag = "(if \{last} { 1 } else { 0 })+2*(if \{fixed} { 1 } else { 0 })"
  let bits = "\{x}+EXP(2,\{r})*(\{tag})"
  let low = "word_add(wasm_bool(last),word_jshl(wasm_bool(fixed),word(1)))"
  let joined = "word_or(word(x),word_jshl(\{low},word(r)))"
  let _ = lemma("enc_tag_bits","∀ x : Num, ∀ r : Num, ∀ last : Bool, ∀ fixed : Bool, "+
    "r < 8 && x < EXP(2,r) → \{joined} == (word(\{bits}) : Word[32]) && \{bits} < EXP(2,r+3)",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      have("\{tag} < EXP(2,3)",seq([@class.asm_cases_tac(tm(last)),@class.asm_cases_tac(tm(fixed)),arw([]),calc(),rw([])])),
      get_fact("enc_append_i32",[r,"3",x,tag],tac=seq([arw([]),@int.asm_arith_tac])),
      get_fact("append_bits_bound",[r,"3",x,tag],tac=arw([])),
      have("\{low} == (word(\{tag}) : Word[32])",seq([@class.asm_cases_tac(tm(last)),@class.asm_cases_tac(tm(fixed)),
        arw([@wasm.thm("wasm_bool"),a("MULT_CLAUSES")]),calc(),@tactics.conv_tac(@words.word_reduce_conv),rw([])])),
      both([thm("append_bits"),@pair.thm("FST")]),arw([])]))
  let take = bits.replace_all(old=fixed,new="(\{fixed_test})")
  lc[10] = "v4"
  lc[11] = "word(r+3)"
  lc[14] = "word(\{take})"
  let post = join_state(lc,"\{ok} && \{take} < EXP(2,r+3)",frame).replace_all(old="vs == NIL",new="vs == \{values(["wasm_bool(\{fixed_test})"])}")
  let header = fragment("fast_selected_header",vars,failed,checked,ops[ops.length()-17:].to_owned(),post,"labs",
    [seq([get_fact("enc_tag_bits",[x,r,last,"fast_use_fixed(\{r},(n : Num),(b : Num))"],tac=arw([])),
      arw([@equal.gsym(w("WORD_ADD"))])])])
  let run = price.then_(header)
  @logic.record("enc_fast_select",@bool.gen_all(run.safe),kind="theorem")
  @logic.record("enc_fast_select_bound",@bool.gen_all(@bool.disch_all(run.term)),kind="theorem")
}

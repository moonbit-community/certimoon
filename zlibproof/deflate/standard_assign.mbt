// One active symbol. The next-code cell is advanced in symbol order,
// the loop reverses exactly its width, and the final store replaces the
// width by the packed (width, code) consumed by the field writer.

///|
fn std_assign() -> Unit raise {
  let ls = "(ls : List[Num])"
  let i = "(i : Num)"
  let d = "EL(\{i},\{ls})"
  let c = "enc_next_code(\{ls},\{i},\{d})"
  let rev = "dynamic_code(\{ls},\{i})"
  let condition = "LENGTH(\{ls}) <= 286 && \{i} < LENGTH(ls) && 0 < \{d} && \{d} <= 15"
  let facts = "∀ ls : List[Num], ∀ i : Num, "
  let _ = lemma("enc_next_i32",facts+condition+" → \{c} < 4294967296 && "+
    "enc_next_code(ls,SUC(i),\{d}) == \{c}+1",
    seq([strip(),get_fact("enc_space_i32",[ls,d]),get_fact("dynamic_symbol_rank",[ls,i,d,"0"],tac=seq([arw([]),@int.asm_arith_tac])),
      get_fact("enc_next_step",[ls,i,d]),have("!(\{d} == 0)",@int.asm_arith_tac),arw([]),
      both([thm("enc_next_code"),thm("code_space")]),@int.asm_arith_tac]))
  let ops = std_ops("validate_and_assign_codes")
  let assign = @basics.dest_list(@kernel.rand(ops[14])).to_array()
  let active = @basics.dest_list(@basics.strip_comb(assign[3]).1.to_array()[1]).to_array()
  let lc = Array::makei(13,i=>"v\{i}")
  lc[0] = "lens"
  lc[4] = "counts"
  lc[6] = "word(\{d})"
  let ptr = "word_add((counts : Word[32]),word_jshl(word(\{d}),word(2)))"
  let args = facts+"∀ lens : Word[32], ∀ counts : Word[32], ∀ rp : \{sassn}, "+fast_regs(lc)
  let mem = (k : String,w : String)=>stars([cell("lens",0,"word(\{w})"),cell(ptr,64,"word(\{k})")],frame)
  let before = join_state(lc,condition,mem(c,d))
  let next = "enc_next_code(\{ls},SUC(\{i}),\{d})"
  let during = mem(next,d)
  lc[7] = ptr
  lc[10] = "word(\{c})"
  lc[11] = zero
  lc[12] = "word(\{d})"
  let init = join_state(lc,condition,during)
  let pre = fragment("std_next_code",args,"rp",before,active[:17].to_owned(),init,"labs",[
    seq([get_fact("enc_next_i32",[ls,i],tac=arw([])),take_star(),
      arw([@equal.gsym(@words.thm("WORD_ADD"))]+star_rules())])])
  let keep = region("(h : \{heap}) => (\{condition}) && \{during}(h)")
  let flip = checked_fragment("enc_std_reverse").subst(only_registers(lc)+[
    (as_word("out"),as_word("word(\{rev})")),("(fp : \{rty})",keep)])
  let start = seq([strip(),arw([]),exs([d,as_word("word(\{c})"),as_word(zero)]),
    get_fact("enc_next_i32",[ls,i],tac=arw([])),arw([thm("enc_remainder"),@words.thm("WORD_SHL_0"),@words.thm("WORD_ADD_0")]),
    val_words_tac(),rw([thm("dynamic_code"),thm("enc_next_code")])])
  let run = pre.then_(flip.pre(tm(init),start))
  lc[10] = "x"
  lc[11] = "word(\{rev})"
  lc[12] = zero
  let exit_ = state_lambda+"vs == NIL && (∃ x : Word[32], lc == \{values(lc)} && (\{condition}) && \{during}(h))"
  let after = state_lambda+"vs == NIL && (∃ x : Word[32], lc == \{values(lc)} && \{mem(next,"\{d}+256*\{rev}")}(h))"
  let store = fragment("std_assign_store",args,"rp",exit_,active[18:].to_owned(),after,"labs",[
    seq([get_fact("enc_join_8",[d,rev]),take_star(),@simp.once_rewrite_tac(ths([@words.thm("WORD_OR_SYM")])),arw(star_rules())])])
  let result = run.then_(store.pre(@logic.triple_l_terms(@kernel.concl(run.safe)).2,seq([strip(),arw([]),exs([as_word("x")]),arw([])])))
  @logic.record("enc_std_assign",@bool.gen_all(result.safe),kind="lemma")
  std_record_bound("std_assign",result)
}

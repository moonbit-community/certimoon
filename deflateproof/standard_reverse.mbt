// The number of bits left is both the loop variant and the split point
// between the reversed prefix and the remaining low bits of the code.

///|
fn std_reverse_laws() -> Unit raise {
  let w = @words.thm
  let wx = "(x : Word[32])"
  let wy = "(y : Word[32])"
  let add = lemma("enc_shl_plus_word","∀ n : Num, ∀ a : Num, ∀ b : Num, "+
    "word_shl(word_add((word(a) : Word[32]),word(b)),n) == word_add(word_shl(word(a),n),word_shl(word(b),n))",
    rw([@equal.gsym(w("WORD_ADD")),w("WORD_SHL_WORD"),@arith.thm("LEFT_ADD_DISTRIB")]))
  let distrib = @bool.gen_all(@equal.conv_rule(@simp.rewrite_conv(ths([w("WORD_VAL")])),
    @bool.ispecl(@list.List(["(n : Num)","val(\{wx})","val(\{wy})"].map(tm)),add)))
  let next = "word_or(word_and(\{wx},word(1)),word_shl(\{wy},1))"
  let step = @bool.gen_all(@words.bitblast_rule(tm("\{next} == word_add(word_and(x,word(1)),word_shl(y,1))")))
  def("enc_remainder","enc_remainder((n : Num),\{wx},\{wy}) == word_add(word(reverse_bits(n,val(x))),word_shl(y,n))")
  let _ = lemma("enc_reverse_move","∀ n : Num, ∀ x : Word[32], ∀ y : Word[32], "+
    "enc_remainder(n,word_jushr(x,word(1)),word_or(word_and(x,word(1)),word_jshl(y,word(1)))) == enc_remainder(SUC(n),x,y)",
    seq([rw([thm("enc_remainder"),w("word_jushr"),w("word_jshl"),w("DIMINDEX_32"),w("VAL_WORD")]),
      calc(),rw([step,distrib,w("WORD_SHL_COMPOSE"),w("WORD_ADD_ASSOC"),thm("enc_reverse_step"),arith("∀ n : Num, 1+n == SUC(n)")])]))
  let _ = lemma("enc_reverse_done","∀ x : Word[32], ∀ y : Word[32], enc_remainder(0,x,y) == y",
    rw([thm("enc_remainder"),thm("reverse_bits"),w("WORD_SHL_ZERO"),w("WORD_ADD_0")]))
}

///|
fn std_reverse() -> Unit raise {
  std_reverse_laws()
  let ops = std_ops("validate_and_assign_codes")
  let assign = @basics.dest_list(@kernel.rand(ops[14])).to_array()
  let active = @basics.dest_list(@basics.strip_comb(assign[3]).1.to_array()[1]).to_array()
  let body = @basics.dest_list(@kernel.rand(active[17])).to_array()
  let lc = Array::makei(13,i=>"v\{i}")
  lc[10] = "x"
  lc[11] = "y"
  lc[12] = "word(n)"
  let args = "∀ out : Word[32], ∀ rp : \{sassn}, "+fast_regs(lc)
  let state = (extra : String)=>state_lambda+"vs == NIL && (∃ n : Num, ∃ x : Word[32], ∃ y : Word[32], "+
    "0 < n && n <= 15 && enc_remainder(n,x,y) == out && (\{extra}) && lc == \{values(lc)} && \{frame}(h))"
  let ranked = state("n == r")
  let smaller = state("n < r")
  let init = state("true")
  lc[11] = "out"
  lc[12] = zero
  let done = state_lambda+"vs == NIL && (∃ x : Word[32], lc == \{values(lc)} && \{frame}(h))"
  let r = "(r : Num)"
  let x = as_word("x")
  let y = as_word("y")
  let change = seq([get_fact("enc_sub",[r,"1"]),@tactics.pop_assum(t=>both([t])),
    have("(((word(\{r}-1) : Word[32]) == word(0)) == (r-1 == 0))",
      seq([rw([@equal.gsym(@words.thm("VAL_EQ"))]),val_words_tac()])),
    @tactics.pop_assum(t=>both([t])),
    have("SUC(\{r}-1) == r",@int.asm_arith_tac)])
  let advance = seq([change,exs(["\{r}-1"]),arw([thm("enc_reverse_move")]),@int.asm_arith_tac])
  let finish = seq([change,@tactics.mp_tac(at("enc_reverse_move",["\{r}-1",x,y])),
    @tactics.pop_assum(t=>rw([t])),arw([thm("enc_reverse_done")])])
  let step = fragment("std_reverse_body",args+"∀ r : Num, ","rp",ranked,body,done,
    "CONS(\{smaller},labs)",[@int.arith_tac,advance,finish])
  let project = seq([strip(),arw([]),exs(["(n : Num)"]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs(["(n : Num)",x,y]),arw([])])]))])
  let run = step.ranked("std_reverse","r","15",init,project,project)
  std_record_bound("std_reverse",run)
}

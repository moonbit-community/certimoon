// Verify the mask-and-shift permutation at all four widths used by
// RFC 1951. The reference side is recursive on the number of bits.

///|
fn fast_reverse() -> Unit raise {
  let w = @words.thm
  let v = "(v : Word[32])"
  let lo = @bool.conjunct1(w("WORD_AND_MASK_WORD"))
  let low = @equal.conv_rule(@calc_num.num_reduce_conv,@bool.ispecl(@list.List([tm(v),tm("1")]),lo))
  let step = lemma("enc_reverse_step","∀ v : Word[32], ∀ k : Num, "+
    "(word(reverse_bits(SUC(k),val(v))) : Word[32]) == word_add(word(reverse_bits(k,val(word_ushr(v,1)))),word_shl(word_and(v,word(1)),k))",
    seq([rw([thm("reverse_bits"),@bool.gen_all(low),w("VAL_WORD_USHR"),w("WORD_SHL_WORD"),w("WORD_ADD")]),calc(),rw([])]))
  let swap = (x : String,m : Int,j : Int)=>
    "word_or(word_and(word_ushr(\{x},\{j}),word(\{m})),word_shl(word_and(\{x},word(\{m})),\{j}))"
  let flip = (x : String,shift : String)=>{
    let y = swap(swap(x,85,1),51,2)
    let z = "word_or(word_shl(word_and(\{y},word(15)),4),word_ushr(\{y},4))"
    "word_ushr(word_or(word_shl(\{z},1),word_ushr(\{x},8)),\{shift})"
  }
  let c = "(c : Num)"
  let wc = "(word(\{c}) : Word[32])"
  let ref_ = (k : Int,x : String)=>{
    let mut t = "(word(0) : Word[32])"
    for i=0;i<k;i=i+1 {
      let mut a = x
      for j=0;j<k-1-i;j=j+1 { a = "word_ushr(\{a},1)" }
      t = "word_add(\{t},word_shl(word_and(\{a},word(1)),\{i}))"
    }
    t
  }
  let widths = [5,7,8,9]
  let rev = widths.map(k=>{
    let m = (1<<k)-1
    let mask = "word_and(\{v},word(\{m}))"
    let bits = @words.bitblast_rule(tm("\{flip(mask,(9-k).to_string())} == \{ref_(k,v)}"))
    let mask_eq = @equal.conv_rule(@calc_num.num_reduce_conv,@bool.ispecl(@list.List([tm(wc),tm(k.to_string())]),lo))
    let mut num = "0"
    for _ in 0..<k { num = "SUC(\{num})" }
    let rhs = lemma("enc_reverse_ref_\{k}","∀ v : Word[32], (word(reverse_bits(\{k},val(v))) : Word[32]) == \{ref_(k,v)}",
      seq([@simp.once_rewrite_tac(ths([arith("\{k} == \{num}")])),rw([step,thm("reverse_bits")]),calc(),rw([])]))
    lemma("enc_reverse_\{k}","∀ c : Num, c < \{1<<k} → \{flip(wc,(9-k).to_string())} == word(reverse_bits(\{k},c))",
      seq([strip(),@tactics.mp_tac(@bool.ispec(tm(wc),@bool.gen_all(bits))),
        rw([mask_eq,@equal.gsym(rhs)]),val_words_tac(),asimp([@arith.thm("MOD_LT")])]))
  })
  let n = "(n : Num)"
  let lc = Array::makei(37,i=>"v\{i}")
  lc[20] = "word(c)"
  lc[25] = "word(n)"
  let args = "∀ c : Num, ∀ n : Num, ∀ rp : \{sassn}, "+fast_regs(lc)
  let choices = widths.map(i=>"\{n} == \{i}").join(" || ")
  def("enc_code_width","enc_code_width(n) == (\{choices})")
  let pre = join_state(lc,"enc_code_width(n) && c < EXP(2,n)",frame)
  lc[21] = "word(reverse_bits(n,c))"
  let post = join_state(lc,"reverse_bits(n,c) < EXP(2,n)",frame).replace_all(old="vs == NIL",new="vs == \{values(["v14",lc[21]])}")
  let bounds = widths.map(k=>@equal.conv_rule(@calc_num.num_reduce_conv,@bool.ispec(tm(k.to_string()),thm("reverse_bits_bound"))))
  let vc = seq([have("(\{choices})",seq([rw([@equal.gsym(thm("enc_code_width"))]),arw([])])),@tactics.pop_assum(t=>@tactics.strip_assume_tac(t)),subst_vars(),
    @tactics.rule_assum_tac(t=>@equal.conv_rule(@calc_num.num_reduce_conv,t)),
    rw([thm("reverse_bits_bound"),w("word_jushr"),w("word_jshl"),w("VAL_WORD"),w("DIMINDEX_32")]),
    @tactics.conv_tac(@words.word_reduce_conv),calc(),asimp(rev+bounds)])
  let part = (x : String,mask : Int,j : Int)=>
    "word_or(word_and(word_jushr(\{x},word(\{j})),word(\{mask})),word_jshl(word_and(\{x},word(\{mask})),word(\{j})))"
  let swapped = part(part(wc,85,1),51,2)
  let octet = "word_or(word_jshl(word_and(\{swapped},word(15)),word(4)),word_jushr(\{swapped},word(4)))"
  let flipped = "word_or(word_jshl(\{octet},word(1)),word_jushr(\{wc},word(8)))"
  let _ = lemma("enc_permutation","∀ c : Num, ∀ n : Num, enc_code_width(n) && c < EXP(2,n) → "+
    "word_jushr(\{flipped},word_sub(word(9),word(n))) == word(reverse_bits(n,c))",
    seq([strip(),vc]))
  let code = field_ops("local.get 14\nlocal.get 20\ni32.const 1",45)
  let permutation = fragment("fast_reverse",args,"rp",pre,code,post,"labs",[vc])
  @logic.record("enc_fast_reverse_bound",@bool.gen_all(@bool.disch_all(permutation.term)),kind="lemma")
}

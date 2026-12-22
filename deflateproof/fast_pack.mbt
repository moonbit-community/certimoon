// The four disjoint fields exhaust exactly 32 bits. The low nine bits
// also represent every literal and the separate EOB sentinel.

///|
fn fast_pack() -> Unit raise {
  let w = @words.thm
  let fields = ["a","b","c","d"]
  let widths = [9,5,5,13]
  let nums = fields.map(a=>"(\{a} : Num)")
  let words = nums.map(a=>"(word(\{a}) : Word[32])")
  let vars = fields.map(a=>"∀ \{a} : Num, ").join("")
  let limits = Array::makei(4,i=>"\{nums[i]} < \{1<<widths[i]}").join(" && ")
  let pack = (vs : Array[String])=>{
    "word_or(word_or(\{vs[0]},word_shl(\{vs[1]},9)),word_or(word_shl(\{vs[2]},14),word_shl(\{vs[3]},19)))"
  }
  let unpack = (tok : String)=>[
    "word_and(\{tok},word(511))",
    "word_and(word_ushr(\{tok},9),word(31))",
    "word_and(word_ushr(\{tok},14),word(31))",
    "word_ushr(\{tok},19)",
  ]
  let sample = Array::makei(4,i=>"(a\{i} : Word[32])")
  let masked = Array::makei(4,i=>"word_and(\{sample[i]},word(\{(1<<widths[i])-1}))")
  let checks = unpack(pack(masked))
  let specs = Array::makei(4,i=>(tm(words[i]),tm(sample[i])))
  let certs = Array::makei(4,i=>@kernel.inst_rule(@list.List(specs),@words.bitblast_rule(tm("\{checks[i]} == \{masked[i]}"))))
  let masks = Array::makei(4,i=>@equal.conv_rule(@calc_num.num_reduce_conv,
    @bool.ispecl(@list.List([tm(words[i]),tm(widths[i].to_string())]),@bool.conjunct1(w("WORD_AND_MASK_WORD")))))
  let simplify = seq([rw(masks),val_words_tac(),asimp([@arith.thm("MOD_LT")])])
  def("enc_pack_token","enc_pack_token(a,b,c,d) == \{pack(words)}")
  let gets = unpack("enc_pack_token(a,b,c,d)")
  let _ = lemma("enc_unpack_token",vars+limits+" → "+Array::makei(4,i=>"\{gets[i]} == \{words[i]}").join(" && "),
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.mp_tac(@bool.conj(certs[0],@bool.conj(certs[1],@bool.conj(certs[2],certs[3])))),rw([thm("enc_pack_token")]),simplify,rw([])]),
    kind="theorem")
}

// The field loop reads a packed token twice for a match. The second
// pass extracts the distance without advancing the token cursor.

///|
fn fast_fields() -> Unit raise {
  let w = @words.thm
  let vars = "∀ a : Num, ∀ b : Num, ∀ c : Num, ∀ d : Num, ∀ rp : \{sassn}, "
  let pre = "a <= 285 && b < 32 && c < 30 && d < 8192"
  def("enc_lbits","enc_lbits(s) == (if s < 285 && s >= 265 { DIV(s-261,4) } else { 0 })")
  def("enc_dbits","enc_dbits(s) == (if s >= 4 { DIV(s,2)-1 } else { 0 })")
  for (kind,m,expr) in [("length",29,"enc_lbits(i+257)"),("distance",30,"enc_dbits(i)")] {
    let _ = lemma("enc_\{kind}_width","∀ i : Num, i < \{m} → \{expr} == SND(\{kind}_formula(i))",
      seq([@tactics.conv_tac(@calc_num.expand_cases_conv),
        rw([thm(kind+"_formula"),thm("enc_lbits"),thm("enc_dbits")]),calc(),rw([@pair.thm("SND")]),calc(),rw([])]))
  }
  let shifts = [1,2,9,14,19].map(j=>lemma("enc_ushr_const_\{j}","∀ v : Word[32], word_jushr(v,word(\{j})) == word_ushr(v,\{j})",
    seq([rw([w("word_jushr"),w("DIMINDEX_32"),w("VAL_WORD")]),calc(),rw([])])))
  let (distance,literal,length) = field_tactics(shifts)
  let ds = Array::makei(37,i=>"v\{i}")
  ds[19] = "enc_pack_token(a,b,c,d)"
  let start = join_state(ds,pre,frame)
  let params = vars+fast_regs(ds)
  ds[21] = "word(c)"
  ds[25] = "word(5)"
  ds[29] = "word(enc_dbits(c))"
  ds[34] = "word(0)"
  ds[35] = "word(d)"
  let dist = join_state(ds,"true",frame)
  let more = fragment("fast_distance_field",params,"rp",start,
    field_ops("i32.const 5\nlocal.set 25\nlocal.get 19",24),dist,"labs",[distance],rules=store_rules)
  @logic.record("enc_fast_distance_field_bound",@bool.gen_all(@bool.disch_all(more.term)),kind="lemma")
  let ls = Array::makei(37,i=>"v\{i}")
  ls[19] = "enc_pack_token(a,b,c,d)"
  let before = join_state(ls,pre,frame)
  let args = vars+fast_regs(ls)
  ls[12] = "wasm_bool(if a < 256 { a >= 144 } else { a >= 280 })"
  ls[13] = "word(a)"
  ls[21] = "word(fixed_code(a))"
  ls[25] = "word(fixed_width(a))"
  ls[29] = "word(enc_lbits(a))"
  ls[34] = "wasm_bool(a > 256)"
  ls[35] = "word(b)"
  let after = join_state(ls,"true",frame)
  let start_ = fragment("fast_litlen_field",args,"rp",before,
    field_ops("local.get 19\ni32.const 511\ni32.and",64),after,"labs",[literal,length],rules=store_rules)
  @logic.record("enc_fast_litlen_field_bound",@bool.gen_all(@bool.disch_all(start_.term)),kind="lemma")
}

///|
fn field_tactics(shifts : Array[@kernel.Thm]) -> (@tactics.Tactic,@tactics.Tactic,@tactics.Tactic) raise {
  let w = @words.thm
  let x = "(a : Num)"
  let y = "(c : Num)"
  let take = seq([get_fact("enc_unpack_token",[x,"(b : Num)",y,"(d : Num)"],tac=@int.asm_arith_tac),arw(shifts),
    arw([thm("val_uge"),thm("val_ugt"),thm("val_ult"),thm("zand_bool"),thm("wasm_bool_zero")]),val_words_tac()])
  let distance = seq([take,rw([thm("enc_dbits"),w("word_ushr")]),val_words_tac(),calc(),
    @class.asm_cases_tac(tm("\{y} >= 4")),arw([]),
    get_fact("enc_sub",["DIV(\{y},2)","1"],tac=@int.asm_arith_tac),arw([])])
  let normal = [thm("val_ult"),thm("wasm_bool_zero"),thm("val_uge"),thm("zand_bool")]
  let setup = seq([take,@tactics.rule_assum_tac(@simp.rewrite_rule(ths(shifts))),
    @logic.use_eqs(t=>@basics.is_eq(t) && (@logic.head_name(@equal.lhs(t)) catch { _ => "" }) == "word_and"),
    both(normal),val_words_tac(),
    arw(normal+[thm("fixed_code"),thm("fixed_width"),thm("enc_lbits")]),val_words_tac()])
  let add = @equal.gsym(w("WORD_ADD"))
  let literal = seq([setup,have("!(\{x} >= 265)",@int.asm_arith_tac),
    @class.asm_cases_tac(tm("\{x} < 144")),
    @tactics.first(@list.List([solve(seq([have("!(\{x} >= 144)",@int.asm_arith_tac),
      arw([@wasm.thm("wasm_bool"),add]),calc(),rw([])])),
      seq([have("\{x} >= 144",@int.asm_arith_tac),arw([@wasm.thm("wasm_bool"),add]),calc(),rw([])])]))])
  let length = seq([setup,have("!(\{x} < 144)",@int.asm_arith_tac),get_fact("enc_sub",[x,"256"]),get_fact("enc_sub",[x,"88"]),
    @class.asm_cases_tac(tm("\{x} < 285 && a >= 265")),
    @tactics.try_tac(seq([get_fact("enc_sub",[x,"261"]),arw([w("word_ushr")]),val_words_tac(),calc(),rw([])])),
    @class.asm_cases_tac(tm("\{x} < 280")),
    @tactics.first(@list.List([solve(seq([have("!(\{x} >= 280)",@int.asm_arith_tac),
      arw([@wasm.thm("wasm_bool"),add]),calc(),rw([])])),
      seq([have("\{x} >= 280",@int.asm_arith_tac),arw([@wasm.thm("wasm_bool"),add]),calc(),rw([])])]))])
  (distance,literal,length)
}

// The token loop supplies the dynamic bit total. The rest of price_dynamic
// reads only the fixed price and incoming carry. All unmentioned bytes,
// in particular the output buffer, stay in the arbitrary frame.

///|
fn std_record_bound(name : String,proof : Fragment) -> Unit raise {
  @logic.record("enc_"+name+"_bound",@bool.gen_all(@bool.disch_all(proof.term)),kind="lemma")
}

///|
fn std_ops(name : String) -> Array[@kernel.Term] raise {
  @basics.dest_list(@wasm.code_of_wat(role(name).wat)).to_array()
}

///|
fn std_commit() -> Unit raise {
  let ops = std_ops("emit_dynamic_block")
  let lc = Array::makei(18,i=>"v\{i}")
  lc[0] = "work"
  let args = (lc+dirty).map(s=>"∀ \{s} : Word[32], ").join("")+
    "∀ rp : \{sassn}, ∀ labs : List[\{sassn}], ∀ fp : \{rty}, "
  let before = join_state(lc,"true",stars(controls(dirty),frame))
  let ws = ["word_add(m0,v2)","word_add(m1,v5)","v8","v7","v1","word(2)"]
  let after = join_state(lc,"true",stars(controls(ws),frame)).replace_all(old="vs == NIL",new="vs == \{values(["v5"])}")
  let commit = fragment("std_commit",args,"rp",before,
    ops[ops.length()-25:].to_owned(),after,"labs",[seq([take_star(),rw(star_rules())])])
  std_record_bound("std_commit",commit)
}

///|
fn std_preflight() -> Unit raise {
  let w = @words.thm
  let _ = lemma("enc_std_small","∀ i : Num, i < 2147483648 → ival((word(i) : Word[32])) == int_of_num(i)",
    seq([strip(),@tactics.mp_tac(@bool.ispec(tm(as_word("word((i : Num))")),w("IVAL_EQ_VAL"))),
      rw([w("DIMINDEX_32")]),calc(),val_words_tac(),@int.asm_arith_tac]))
  let all = std_ops("try_dynamic")
  let lc = Array::makei(18,i=>"v\{i}")
  lc[4] = "word(avail)"
  lc[16] = "word(needed)"
  let args = "∀ avail : Num, ∀ needed : Num, "+fast_regs(lc)
  let pre = join_state(lc,"avail < 2147483648 && needed < 2147483648",frame)
  let after = join_state(lc,"needed <= avail",frame)
  let failed = join_state(lc,"avail < needed",frame).replace_all(old="vs == NIL",new="vs == \{values([full])}")
  let check = seq([get_fact("enc_std_small",["(avail : Num)"]),get_fact("enc_std_small",["(needed : Num)"]),
    both([thm("wasm_bool_zero"),w("WORD_ILT")]),arw([]),@int.asm_arith_tac])
  let stop = all.length()-12
  let proof = fragment("std_preflight",args,failed,pre,all[stop-4:stop].to_owned(),after,"labs",
    [seq([return_value(),check]),check])
  std_record_bound("std_preflight",proof)
}

///|
fn std_choose() -> Unit raise {
  let w = @words.thm
  let a = @arith.thm
  let ops = std_ops("price_dynamic")[6:].to_owned()
  let lc = Array::makei(12,i=>"v\{i}")
  lc[0] = "work"
  lc[2] = "word(n)"
  lc[5] = "word(d)"
  lc[6] = "wasm_bool(last)"
  let vars = "∀ work : Word[32], ∀ n : Num, ∀ r : Num, ∀ f : Num, ∀ d : Num, ∀ last : Bool, "+fast_regs(lc)
  let mem = stars([cell("work",327744,"word(f)"),cell("work",12,"word(r)")],frame)
  let pre = "n <= 32768 && r < 8 && f < 4294967296 && d <= 2097152"
  let before = join_state(lc,pre,mem)
  let first = join_state(lc,pre+" && d < f",mem)
  lc[2] = "word(n+5)"
  let second = join_state(lc,pre+" && d < f && d < 8*(n+5)",mem)
  lc[2] = "word(fast_stored_size(r,n))"
  lc[5] = "word(r+d)"
  lc[11] = "word(r)"
  let last = join_state(lc,pre+" && d < f && fast_use_fixed(r,n,d)",mem)
  let hit = "standard_type(true,r,n,f,d) == 2"
  let result = (v : String,fact : String)=>state_lambda+"vs == \{values([v])} && (\{fact}) && \{mem}(h)"
  let fail = result(zero,"!(\{hit})")
  let ok = result("word(FST(fast_cost(last,r,n,d)))",hit)
  let simp = [arith("∀ i : Num, ∀ j : Num, (i >= j) == !(i < j)"),thm("wasm_bool_zero"),thm("val_uge"),thm("val_ugt"),@equal.gsym(w("WORD_ADD")),thm("enc_scale_8"),
    thm("enc_bool_add"),arith("∀ i : Num, (i > 5) == (5 < i)")]
  let branch = seq([both(simp),val_words_tac(),both(simp),val_words_tac(),
    take_star(),both(simp+star_rules()),arw([thm("standard_dynamic_choice"),thm("fast_use_fixed"),thm("fast_stored_size")]+star_rules()),
    arw([]),@tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(@list.List([solve(@tactics.first_assum(t=>@tactics.accept_tac(t))),@int.asm_arith_tac]))])
  let reject = seq([return_value(),branch])
  let finish = seq([@class.bool_cases_tac(tm("(last : Bool)")),take_star(),
    arw([thm("fast_cost"),thm("standard_dynamic_choice"),@pair.thm("FST"),@wasm.thm("wasm_bool"),
      @equal.gsym(w("WORD_MUL")),@equal.gsym(w("WORD_ADD")),a("MULT_CLAUSES"),a("ADD_CLAUSES")]+star_rules()),
    have("(r : Num)+(d : Num)+7 < 4294967296 && r+d < 4294967296",@int.asm_arith_tac),
    @logic.split_conjs(),asimp([thm("enc_shift_3")]),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("fast_use_fixed")]))),@logic.split_conjs(),arw([])])
  let proof = fragment("std_choose",vars,fail,before,ops,ok,"labs",
    [reject,branch,reject,branch,reject,branch,finish],afters=[first,second,last])
  std_record_bound("std_choose",proof)
}

///|
fn standard_price_rules() -> Unit raise {
  std_commit()
  std_preflight()
  std_choose()
}

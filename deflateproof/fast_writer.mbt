// Take a straight-line range of instructions from the unique occurrence
// of a marker in the extracted block body. The proof statement includes
// the actual instructions, including the compiler's local allocation.

///|
fn field_ops(first : String, count : Int) -> Array[@kernel.Term] raise {
  let lines = role("encode_block").wat.split("\n").take_while(s=>s != "end").map(s=>s.trim().to_owned()).collect()
  let marker = first.split("\n").map(s=>s.to_owned()).collect()
  let matches = []
  for i,s in lines {
    if s == marker[0] && i+marker.length() <= lines.length() && lines[i:i+marker.length()].to_owned() == marker { matches.push(i) }
  }
  guard matches is [i] else { raise Failure("ambiguous field code") }
  @basics.dest_list(@wasm.code_of_wat(lines[i:i+count].to_owned().join("\n"))).to_array()
}

///|
fn fast_writer() -> Unit raise {
  let r = "(r : Num)"
  let n = "(n : Num)"
  let k = "(k : Num)"
  let x = "(x : Num)"
  let y = "(y : Num)"
  let hold = "(hold : Num)"
  let joined = "\{x}+EXP(2,\{n})*\{y}"
  let newbuf = "\{hold}+EXP(2,\{r})*(\{joined})"
  let pre = "r < 8 && hold < EXP(2,r) && n <= 9 && n+k <= 18 && x < EXP(2,n) && y < EXP(2,k)"
  let lc = Array::makei(37,i=>"v\{i}")
  lc[11] = "word(r)"
  lc[14] = "word(hold)"
  lc[21] = "word(x)"
  lc[25] = "word(n)"
  lc[29] = "word(k)"
  lc[35] = "word(y)"
  let args = ["r","hold","n","k","x","y"].map(s=>"∀ \{s} : Num, ").join("")+
    lc.filter(s=>s.has_prefix("v")).map(s=>"∀ \{s} : Word[32], ").join("")+
    "∀ rp : \{sassn}, ∀ labs : List[\{sassn}], ∀ fp : \{rty}, "
  let before = "st(\{values(["word(hold)","word(x)"])},\{values(lc)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{pre}) && \{frame}(h))"
  lc[11] = "word(r+(n+k))"
  lc[12] = "word(\{joined})"
  lc[14] = "word(\{newbuf})"
  let after = join_state(lc,"\{newbuf} < EXP(2,r+(n+k)) && r+(n+k) <= 25",frame)
  let room = seq([@tactics.match_mp_tac(thm("append_bits_bound")),arw([])])
  let vc = seq([
    get_fact("enc_append_i32",[n,k,x,y],tac=seq([arw([]),@int.asm_arith_tac])),
    have("\{joined} < EXP(2,\{n}+\{k})",room),
    get_fact("enc_append_i32",[r,"\{n}+\{k}",hold,joined],tac=seq([arw([]),@int.asm_arith_tac])),
    have("\{newbuf} < EXP(2,\{r}+(\{n}+\{k}))",room),
    both([thm("append_bits"),@pair.thm("FST"),@equal.gsym(@words.thm("WORD_ADD"))]),arw([]),@int.asm_arith_tac,
  ])
  let append = fragment("fast_append",args,"rp",before,field_ops("local.get 35",15),after,"labs",[vc])
  @logic.record("enc_fast_append_bound",@bool.gen_all(@bool.disch_all(append.term)),kind="lemma")
}

///|
fn fast_drain() -> Unit raise {
  let a = @arith.thm
  let w = @words.thm
  let n = "(n : Num)"
  let x = "(x : Num)"
  let _ = lemma("enc_drain_i32","∀ n : Num, ∀ x : Num, 8 <= n && n <= 25 && x < EXP(2,n) → "+
    "word_jushr((word(x) : Word[32]),word(8)) == word(DIV(x,256)) && "+
    "(word_zx((word(x) : Word[32])) : Word[8]) == word(x) && DIV(x,256) < EXP(2,n-8)",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      get_fact("enc_field_small",[n,x],tac=seq([arw([]),@int.asm_arith_tac])),
      have("EXP(2,\{n}) == EXP(2,n-8)*256",seq([
        @tactics.mp_tac(@bool.ispecl(@list.List([tm("2"),tm("\{n}-8"),tm("8")]),a("EXP_ADD"))),
        have("(\{n}-8)+8 == n",@int.asm_arith_tac),arw([]),calc(),rw([])])),
      rw([w("word_jushr"),w("word_ushr"),w("word_zx"),w("DIMINDEX_32")]),val_words_tac(),
      calc(),asimp([a("RDIV_LT_EQ"),arith("!(256 == 0)")]),@int.asm_arith_tac]))
  let lc = Array::makei(37,i=>"v\{i}")
  lc[10] = "word_add(dst,word(\{pos}))"
  lc[11] = "word(n)"
  lc[14] = "word(x)"
  let args = "∀ n : Num, ∀ x : Num, ∀ dst : Word[32], ∀ buf : \{bs}, ∀ prefix : \{bs}, "+
    lc.filter(s=>s.has_prefix("v")).map(s=>"∀ \{s} : Word[32], ").join("")+
    "∀ rp : \{sassn}, ∀ labs : List[\{sassn}], ∀ fp : \{rty}, "
  let req = "8 <= n && n <= 25 && x < EXP(2,n) && \{pos} < \{cap} && \{dest_bounds}"
  let before = join_state(lc,req,stars([output(prefix_bytes)],frame))
  lc[10] = "word_add(dst,word(\{pos}+1))"
  lc[11] = "word(n-8)"
  lc[14] = "word(DIV(x,256))"
  let next = "APPEND(\{prefix_bytes},[(word(x) : Word[8])])"
  let after = join_state(lc,"DIV(x,256) < EXP(2,n-8) && n-8 <= 17",stars([output(next)],frame))
  let put = seq([get_fact("enc_dest",[dst,pos]),arw([]),@int.asm_arith_tac])
  let done = seq([get_fact("enc_drain_i32",[n,x],tac=arw([])),
    get_fact("enc_sub",[n,"8"]),have("\{n}-8 <= 17",@int.asm_arith_tac),take_star(),arw([@equal.gsym(w("WORD_ADD_ASSOC")),@equal.gsym(w("WORD_ADD"))])])
  let drain = fragment("fast_drain",args,"rp",before,
    field_ops("local.get 10\nlocal.get 14\ni32.store8 offset=0 align=2**0\nlocal.get 10\ni32.const 1\ni32.add\nlocal.set 10\nlocal.get 11",15),
    after,"labs",[put,done],rules=["enc_put"]+@logic.step_rules)
  @logic.record("enc_fast_drain_bound",@bool.gen_all(@bool.disch_all(drain.term)),kind="lemma")
}

///|
fn fast_commit() -> Unit raise {
  let lc = Array::makei(37,i=>"v\{i}")
  lc[8] = "work"
  let names = lc + dirty
  let args = names.map(s=>"∀ \{s} : Word[32], ").join("")+
    "∀ rp : \{sassn}, ∀ labs : List[\{sassn}], ∀ fp : \{rty}, "
  let before = join_state(lc,"true",stars(controls(dirty),frame))
  let ws = ["word_add(m0,v3)","word_add(m1,v16)","v14","v11","v23","v24"]
  let after = join_state(lc,"true",stars(controls(ws),frame)).replace_all(old="vs == NIL",new="vs == \{values(["v16"])}")
  let commit = fragment("fast_commit",args,"rp",before,
    field_ops("local.get 8\nlocal.get 8\ni32.load offset=0 align=2**0\nlocal.get 3",25),
    after,"labs",[seq([take_star(),rw(star_rules())])])
  @logic.record("enc_fast_commit_bound",@bool.gen_all(@bool.disch_all(commit.term)),kind="lemma")
}

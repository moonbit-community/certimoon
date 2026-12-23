// Dynamic fields have width at most 15. The writer drains before the
// next append, keeping at most seven bits from the preceding field.

///|
fn std_writer_ops() -> Array[@kernel.Term] raise {
  let loop_ = @basics.dest_list(@kernel.rand(std_ops("emit_dynamic_block")[15])).to_array()
  @basics.dest_list(@kernel.rand(loop_[0])).to_array()
}

///|
fn std_append() -> Unit raise {
  let w = @words.thm
  let r = "(r : Num)"
  let x = "(x : Num)"
  let k = "(k : Num)"
  let y = "(y : Num)"
  let next = "\{x}+EXP(2,\{r})*\{y}"
  let lc = Array::makei(18,i=>"v\{i}")
  lc[7] = "word(r)"
  lc[8] = "word(x)"
  lc[15] = "word(k)"
  let args = "∀ r : Num, ∀ x : Num, ∀ k : Num, ∀ y : Num, ∀ rp : \{sassn}, "+fast_regs(lc)
  let req = "r < 8 && x < EXP(2,r) && k <= 15 && y < EXP(2,k)"
  let stack = values(["word(x)","word(y)"])
  let before = join_state(lc,req,frame).replace_all(old="vs == NIL",new="vs == \{stack}")
  lc[12] = "word(y)"
  lc[7] = "word(r+k)"
  lc[8] = "word(\{next})"
  let after = join_state(lc,"r+k <= 22 && \{next} < EXP(2,r+k)",frame)
  let ops = std_writer_ops()
  let vc = seq([get_fact("enc_append_i32",[r,k,x,y],tac=seq([arw([]),@int.asm_arith_tac])),
    have("\{next} < EXP(2,\{r}+\{k})",seq([@tactics.match_mp_tac(thm("append_bits_bound")),arw([])])),
    arw([@equal.gsym(w("WORD_ADD")),thm("append_bits"),@pair.thm("FST")]),@int.asm_arith_tac])
  let proof = fragment("std_append",args,"rp",before,ops[3:12].to_owned(),after,"labs",[vc])
  std_record_bound("std_append",proof)
}

///|
fn std_btype() -> Unit raise {
  let w = @words.thm
  let r = "(r : Num)"
  let x = "(x : Num)"
  let hdr = "(last : Num)+4"
  let joined = "\{x}+EXP(2,\{r})*(\{hdr})"
  let lc = Array::makei(18,i=>"v\{i}")
  lc[0] = "work"
  lc[6] = "word(last)"
  let args = "∀ x : Num, ∀ r : Num, ∀ last : Num, ∀ work : Word[32], ∀ rp : \{sassn}, "+fast_regs(lc)
  let mem = stars([cell("work",8,"word(x)"),cell("work",12,"word(r)")],frame)
  let before = join_state(lc,"r < 8 && x < EXP(2,r) && last <= 1",mem)
  lc[7] = "word(r+3)"
  lc[8] = "word(\{joined})"
  let after = join_state(lc,"\{joined} < EXP(2,r+3) && r+3 <= 10",mem)
  let vc = seq([have("\{hdr} < EXP(2,3)",seq([calc(),@int.asm_arith_tac])),
    get_fact("enc_append_i32",[r,"3",x,hdr],tac=seq([arw([]),@int.asm_arith_tac])),
    have("\{joined} < EXP(2,\{r}+3)",seq([@tactics.match_mp_tac(thm("append_bits_bound")),arw([])])),
    have("(r : Num)+3 <= 10",@int.asm_arith_tac),take_star(),arw([@equal.gsym(w("WORD_ADD")),thm("append_bits"),@pair.thm("FST")]+star_rules()),@int.asm_arith_tac])
  let proof = fragment("std_btype",args,"rp",before,std_ops("emit_dynamic_block")[:15].to_owned(),after,"labs",[vc])
  std_record_bound("std_btype",proof)
}

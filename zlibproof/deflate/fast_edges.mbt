// After preflight the two block types share the same three-bit append.
// A stored block aligns immediately. Fixed blocks align only at BFINAL.

///|
fn fast_edges() -> Unit raise {
  let w = @words.thm
  let l = @lists.thm
  let r = "(r : Num)"
  let x = "(x : Num)"
  let lc = Array::makei(37,i=>"v\{i}")
  lc[7] = "word(last)"
  lc[11] = "word(r)"
  lc[14] = "word(x)"
  lc[24] = "word(fixed)"
  let joined = "\{x}+EXP(2,\{r})*((last : Num)+2*(fixed : Num))"
  let args = "∀ x : Num, ∀ r : Num, ∀ last : Num, ∀ fixed : Num, ∀ rp : \{sassn}, "+fast_regs(lc)
  let before = join_state(lc,"r < 8 && x < EXP(2,r) && last <= 1 && fixed <= 1",frame)
  lc[11] = "word(r+3)"
  lc[14] = "word(\{joined})"
  let after = join_state(lc,"\{joined} < EXP(2,r+3) && (fixed == 0 → \{joined} < 256)",frame)
  let hdr = "(last : Num)+2*(fixed : Num)"
  let vc = seq([have("\{hdr} < EXP(2,3)",seq([calc(),@int.asm_arith_tac])),
    get_fact("enc_append_i32",[r,"3",x,hdr],tac=seq([arw([]),@int.asm_arith_tac])),
    have("\{joined} < EXP(2,\{r}+3)",seq([@tactics.match_mp_tac(thm("append_bits_bound")),arw([])])),
    have("EXP(2,\{r}) <= 128",seq([@tactics.mp_tac(@bool.ispecl(@list.List([tm("2"),tm(r),tm("7")]),@arith.thm("LE_EXP"))),calc(),@int.asm_arith_tac])),
    both([thm("append_bits"),@pair.thm("FST")]),
    get_fact("enc_shl",["1","(fixed : Num)"]),arw([]),calc(),
    arw([@equal.gsym(w("WORD_ADD")),thm("append_bits"),@pair.thm("FST")]),
    @tactics.disch_tac,arw([@arith.thm("MULT_CLAUSES"),@arith.thm("ADD_CLAUSES")]),
    have("(last : Num) == 0 || last == 1",@int.asm_arith_tac),@tactics.pop_assum(t=>@tactics.strip_assume_tac(t)),
    arw([@arith.thm("MULT_CLAUSES")]),@int.asm_arith_tac])
  let head = fragment("fast_header",args,"rp",before,field_ops("local.get 14\nlocal.get 7\nlocal.get 24",14),after,"labs",[vc])
  @logic.record("enc_fast_header_bound",@bool.gen_all(@bool.disch_all(head.term)),kind="lemma")
  let regs = Array::makei(37,i=>"v\{i}")
  regs[10] = "word_add(dst,word(\{pos}))"
  regs[11] = "word(r+3)"
  regs[14] = "word(x)"
  let vars = "∀ r : Num, ∀ x : Num, ∀ dst : Word[32], ∀ buf : \{bs}, ∀ prefix : \{bs}, ∀ rp : \{sassn}, "
  let mem = (p : String)=>stars([output(p)],frame)
  let spill = "(5 < r)"
  let off = "(if \{spill} { 1 } else { 0 })"
  let req = "r < 8 && x < 256 && \{dest_bounds} && \{pos}+1+\{off} <= \{cap}"
  let start = join_state(regs,req,mem(prefix_bytes))
  let plus = "APPEND(\{prefix_bytes},[(word(\{x}) : Word[8])])"
  regs[10] = "word_add(dst,word(\{pos}+\{off}))"
  let finish = join_state(regs,"true",mem("if \{spill} { APPEND(\{plus},[word(0)]) } else { \{plus} }"))
  let gate = seq([both([thm("val_ugt"),thm("wasm_bool_zero")]),val_words_tac(),
    both([arith("∀ r : Num, (r+3 > 8) == (5 < r)")])])
  let add = [@equal.gsym(w("WORD_ADD_ASSOC")),@equal.gsym(w("WORD_ADD"))]
  let put = seq([get_fact("enc_dest",[dst,pos],tac=@int.asm_arith_tac),
    arw([]),@int.asm_arith_tac])
  let more = seq([gate,arw([]),get_fact("enc_dest",[dst,"\{pos}+1"]),
    arw(add+[l("LENGTH_APPEND"),l("LENGTH")]),@int.asm_arith_tac])
  let done = seq([gate,take_star(),arw(add+[w("word_zx"),@arith.thm("ADD_CLAUSES")]),val_words_tac(),rw([])])
  let pad = fragment("fast_align",vars+fast_regs(regs),"rp",start,
    field_ops("local.get 10\nlocal.get 14\ni32.store8 offset=0 align=2**0\nlocal.get 11",14),finish,
    "labs",[put,more,done,done],rules=store_rules)
  @logic.record("enc_fast_align_bound",@bool.gen_all(@bool.disch_all(pad.term)),kind="lemma")
}
///|
fn fast_finish(dynamic~ : Bool = false) -> Unit raise {
  let w = @words.thm
  let lc = Array::makei(if dynamic {18} else {37},i=>"v\{i}")
  let (flag,ptr,bits,hold) = if dynamic { (6,4,7,8) } else { (7,10,11,14) }
  lc[flag] = "wasm_bool(last)"
  lc[ptr] = "word_add(dst,word(\{pos}))"
  lc[bits] = "word(n)"
  lc[hold] = "word(x)"
  let args = "∀ last : Bool, ∀ n : Num, ∀ x : Num, ∀ dst : Word[32], ∀ buf : \{bs}, ∀ prefix : \{bs}, ∀ rp : \{sassn}, "+fast_regs(lc)
  let put = "(last && !(n == 0))"
  let req = "n < 8 && x < EXP(2,n) && \{dest_bounds} && \{pos} <= \{cap} && (\{put} → \{pos} < \{cap})"
  let pre = join_state(lc,req,stars([output(prefix_bytes)],frame))
  lc[hold] = "word(if last { 0 } else { x })"
  let bytes = "(if \{put} { APPEND(\{prefix_bytes},[(word(x) : Word[8])]) } else { prefix })"
  let written = stars([output(bytes)],frame)
  let post = if dynamic {
    lc[bits] = "word(if last { 0 } else { n })"
    join_state(lc,"true",written)
  } else {
    join_state(lc,"true",written).replace_all(old="vs == NIL",
      new="vs == \{values(["word(if last { 0 } else { n })"])}")
  }
  let gate = seq([both([thm("zand_bool"),@equal.gsym(w("VAL_EQ"))]),val_words_tac()])
  let write = seq([gate,have("\{pos} < \{cap}",@meson.asm_meson_tac(ths([]))),
    get_fact("enc_dest",[dst,pos]),arw([@arith.thm("ADD_CLAUSES")])])
  let stop = seq([gate,have("(last : Bool) && !((n : Num) == 0)",arw([])),@logic.split_conjs(),
    take_star(),arw([w("word_zx")]),get_fact("enc_field_small",["(n : Num)","(x : Num)"],tac=seq([arw([]),@int.asm_arith_tac])),
    val_words_tac(),rw([])])
  let keep = seq([gate,@class.asm_cases_tac(tm("(last : Bool)")),arw([]),
    have("(n : Num) == 0",@meson.asm_meson_tac(ths([]))),
    have("(x : Num) == 0",seq([@tactics.undisch_tac(tm("(x : Num) < EXP(2,(n : Num))")),arw([]),calc(),@int.arith_tac])),
    arw([])])
  let name = if dynamic {"std_finish"} else {"fast_finish"}
  let ops = if dynamic {
    std_ops("emit_dynamic_block")[16:22].to_owned()
  } else {
    field_ops("local.get 7\nlocal.get 11\ni32.const 0\ni32.ne",15)
  }
  let close = fragment(name,args,"rp",pre,ops,post,"labs",[write,stop,keep],rules=store_rules)
  @logic.record("enc_"+name+"_bound",@bool.gen_all(@bool.disch_all(close.term)),kind="lemma")
}

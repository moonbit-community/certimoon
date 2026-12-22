// One cursor for both loops. The rank is the number of bytes still
// unread, independent of the incoming public register and alignment.

///|
fn fold_inv(rank : String) -> String {
  let regs = values(["crc_cursor(c,input,val(off),i)",
    "word_add(src,word(val(off)+i))","tmp","word(val(n)-i)","t"])
  state_lambda +
  "vs == NIL && (∃ i : Num, ∃ tmp : Word[32], lc == \{regs} && i <= val(n) && \{rank} && \{update_limits} && \{update_mem(frame)}(h))"
}

///|
fn fold_rank() -> @tactics.Tactic raise {
  seq([strip(),arw([]),exs(["val((n : Word[32]))-(i : Num)"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([
      @int.asm_arith_tac,
      seq([exs(["(i : Num)","(tmp : Word[32])"]),arw([])]),
    ]))])
}

///|
fn fold_facts() -> @tactics.Tactic raise {
  seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([
    thm("val_ugt"),@equal.gsym(@words.thm("VAL_EQ")),
    arith("∀ x : Num, ∀ y : Num, (x > y) == (y < x)"),
  ]))),val_words_tac(),arw([@arith.thm("ADD_CLAUSES")])])
}

///|
fn fold_vcs(k : Int) -> Array[@tactics.Tactic] raise {
  let facts = fold_facts()
  let read = seq([facts,@int.asm_arith_tac])
  let index = @tactics.first(@list.List(["low","high"].map(s => solve(seq([
    @tactics.match_mp_tac(thm("crc_index_"+s)),calc(),
  ])))))
  let step = seq([
    @logic.subst_only("r"),facts,exs(["(i : Num)+\{k}"]),
    have("(i : Num)+\{k} <= val((n : Word[32]))",@int.asm_arith_tac),
    have("val((off : Word[32]))+(i : Num)+\{k} <= LENGTH((input : \{bs}))",@int.asm_arith_tac),
    have("val((off : Word[32]))+(i : Num) < LENGTH((input : \{bs}))",@int.asm_arith_tac),
    val_words_tac(),
    asimp([thm("crc_cursor_eight"),thm("crc_cursor_one"),thm("crc_byte_table"),thm("crc_word_decrement"),
      @arith.thm("ADD_CLAUSES"),@words.thm("WORD_ADD"),@words.thm("WORD_ADD_ASSOC")]),
    @int.asm_arith_tac,
  ])
  let done = seq([facts,exs(["(i : Num)"]),arw([]),@int.asm_arith_tac])
  if k == 8 {
    [read,index,index,index,index,read,index,index,index,index,step,done]
  } else {
    [read,index,step,done]
  }
}

///|
fn prove_fold(f : FunctionSpec) -> Fragment raise {
  let vars = f.binders().map(v => "∀ \{v}, ").join("")+"∀ rp : \{sassn}, "
  let p = body_pre("(\{f.pre})","args",f.zeros())
  let q = body_post("(\{f.post})")
  let (start,eight,rest) = split_loop(@wasm.code_of_wat(role("fold").wat))
  let (gap,tail,finish) = split_loop(@lists.mk_list(@list.List(rest),@kernel.type_of(rest[0])))
  assert_true(gap.is_empty())
  let init = fold_inv("val(n)-i < val(n)+1")
  let completed = fold_inv("val(n) <= i")
  let pre = fragment("crc_fold_enter",vars+"∀ args : List[Value], ","rp",p,start,init,"[rp]",[
    seq([exs(["0"]),rw([thm("crc_cursor_start"),@arith.thm("SUB_0"),@arith.thm("ADD_CLAUSES"),
      @words.thm("WORD_VAL"),@words.thm("WORD_ADD_0")]),@int.asm_arith_tac]),
  ],rws=[thm("xor_ones")])
  let run = (k : Int, code : @kernel.Term, after : String) => {
    let name = "crc_fold_\{k}"
    let before = fold_inv("val(n)-i == (r : Num)")
    let dec = fold_inv("val(n)-i < (r : Num)")
    let lookups = ["low7","low6","low5","high4","low3","low2","low1","high0","low0"]
    let b = fragment(name,vars+"∀ r : Num, ","rp",before,@basics.dest_list(code).to_array(),after,
      "[\{dec},rp]",fold_vcs(k),
      rules=["st_crc_tab_load","crc_input_load","st_crc_byte_load"]+@logic.step_rules,
      rws=[thm("crc_slices_length")]+lookups.map(s => thm("crc_lookup_"+s)))
    b.ranked(name+"_loop","r","val((n : Word[32]))",init,fold_rank(),fold_rank())
  }
  let words = run(8,eight,init)
  let bytes = run(1,tail,completed)
  let end = fragment("crc_fold_finish",vars,"rp",completed,finish,q,"[rp]",[
    seq([have("(i : Num) == val((n : Word[32]))",@int.asm_arith_tac),
      arw([thm("crc32_public"),thm("crc_cursor")])]),
  ],rws=[thm("xor_ones")])
  share_fold(pre.then_(words).then_(bytes).then_(end))
}

///|
let shared_fold : Ref[Fragment?] = Ref::{ val: None }

///|
fn share_fold(proof : Fragment) -> Fragment {
  shared_fold.val = Some(proof)
  proof
}

///|
/// Other closures can specialize this proof of the extracted instruction
/// list to their own call environment and return assertion. The consumer
/// must establish equality with its own extracted code in the kernel.
pub fn fold_proof() -> (String, String, @kernel.Thm, @kernel.Thm) raise {
  load()
  let spec = functions()[role("fold").ordinal]
  let proof = shared_fold.val.unwrap()
  (spec.pre,spec.post,proof.safe,proof.term)
}

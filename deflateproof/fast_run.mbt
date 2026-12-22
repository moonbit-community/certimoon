// The loop owns the complete source and dictionary. Only the current
// window and payload are loaned to encode_block. In particular the
// history need not be adjacent to the current block on iteration zero.

///|
let fast_run_vars : Array[String] = ["src","input","dst","buf","head","hp","seed","work","tape0","heads0","zfact"]

///|
let fast_params : Array[String] = [src,"word(\{source_len})",dst,"word(\{cap})","word(\{origin})",hp,"word(\{seed_len})","word(1)",wp]

///|
let fast_run_req = "(zfact : Bool) && \{dest_bounds} && \{seed_ok} && \{source_ok} && val(\{wp})+196672 <= 4294967296 && \{origin} <= \{cap}"

///|
let fast_pair = "star(\{seed_mem},\{source_mem})"

///|
fn fast_run_mem(p : String,words : Array[String],tape : String,slots : String) -> String {
  stars([fast_pair,output(p)]+controls(words)+fast_private(tape,slots),frame)
}

///|
let before_tape = "(before_tape : \{word_list})"

///|
let before_heads = "(before_heads : \{word_list})"

///|
let fast_loop_words : Array[String] = ["word(\{start})","word(LENGTH(\{framed_wire}))","word(\{wire_carry})","word(\{wire_bits})","old4","old5"]

///|
let fast_loop_mem : String = fast_run_mem(framed_wire,fast_loop_words,before_tape,before_heads)

///|
let fast_loop_position = "LENGTH(\{framed_wire})"

///|
let fast_loop_req = "\{fast_run_req} && \{fast_loop_pre} && \{fast_loop_position} <= \{cap} && \{fast_space(before_tape,before_heads)}"

///|
let fast_loop_regs : Array[String] = fast_params+["word(\{start})","word(\{fast_loop_position})"]+scratch_regs

///|
let fast_step_vars : Array[String] = ["lead","xs","wire","carry","rembits","before_tape","before_heads","old4","old5"]+scratch_regs

///|
let fast_step_fields : Array[String] = fast_step_vars.map(v=>"(\{typed(v)})")

///|
let fast_step_req = "\{fast_loop_req} && \{chunk} == \{rank}"

///|
fn fast_step_state(cond : String) -> String {
  state_lambda+fast_step_vars.map(v=>"∃ \{typed(v)}, ").join("")+
    "vs == NIL && lc == \{values(fast_loop_regs)} && (\{fast_loop_req} && \{chunk} \{cond}) && \{fast_loop_mem}(h)"
}

///|
let fast_step_init : String = fast_step_state("< \{source_len}+1")

///|
let fast_run_out = "APPEND(\{head},\{fast_wire_out})"

///|
let fast_run_size = "LENGTH(\{fast_run_out})"

///|
let fast_run_ret = "(if (ok : Bool) { word(\{fast_run_size}) } else { \{full} })"

///|
let fast_run_limit = "deflate_bound(\{source_len},\{origin})"

///|
let fast_run_ok : String = "(zfact : Bool) && \{fast_run_size} <= \{cap} && \{fast_space(workspace_tape,fast_slots)} && "+
  "(if (ok : Bool) { \{idx} == \{source_len} && m2 == word(0) && m3 == word(0) && "+
  "fast_wire(\{fast_seed_bytes},\{source},\{fast_wire_out}) && LENGTH(\{fast_wire_out}) <= deflate_bound(\{source_len},0) } "+
  "else { !(\{fast_run_limit} <= \{cap}) })"

///|
let fast_run_words : Array[String] = ["word(\{idx})","word(\{fast_run_size})","m2","m3","m4","m5"]

///|
let fast_run_after : String = fast_run_mem(fast_run_out,fast_run_words,workspace_tape,fast_slots)

///|
let fast_run_exists : String = "∃ ok : Bool, ∃ out : \{bs}, ∃ idx : Num, ∃ tape : \{word_list}, ∃ slots : \{word_list}, "+
  "∃ m2 : Word[32], ∃ m3 : Word[32], ∃ m4 : Word[32], ∃ m5 : Word[32], "

///|
fn fast_blocks_spec() -> FunctionSpec {
  let mem = fast_run_mem(head,committed("0",origin),fast_tape0,fast_heads0)
  let f = function_spec("fast_blocks",fast_run_vars,fast_params,5,mem,zero,frame,
    requires="\{fast_run_req} && \{fast_space(fast_tape0,fast_heads0)}")
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    fast_run_exists+"args == \{values([fast_run_ret])} && (\{fast_run_ok}) && \{fast_run_after}(h)"
  {..f,post}
}

///|
let fast_run_exit : String = state_lambda+"vs == NIL && ("+fast_run_exists+
  scratch_regs.map(v=>"∃ \{typed(v)}, ").join("")+
  "lc == \{values(fast_params+["word(\{source_len})",fast_run_ret]+scratch_regs)} && (\{fast_run_ok}) && \{fast_run_after}(h))"


///|
fn prove_fast_blocks(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> BoundBody raise {
  let f = pick(funcs,"fast_blocks")
  let (step,steps) = fast_iteration(funcs,specs)
  let iter = rank_body(step,fast=true)
  let (before,_,tail) = split_loop(@wasm.code_of_wat(role("blocks").wat))
  let body = tm(f.body())
  let a = @basics.strip_comb(@basics.strip_forall(body).1).1.to_array()
  let init = seq([exs([nil,source,nil,"0","0",fast_tape0,fast_heads0,as_word(zero),as_word(zero)]),
    arw([thm("enc_stream_init"),@lists.thm("APPEND_NIL"),@lists.thm("LENGTH")]),@int.asm_arith_tac])
  let begin = segment("enc_fast_blocks_enter",body,a[5],before,tm(fast_step_init),vcs=[init])
  let end = segment("enc_fast_blocks_exit",body,tm(fast_run_exit),tail,a[7],
    vcs=[seq([exs(["(ok : Bool)",fast_wire_out,idx,workspace_tape,fast_slots]+dirty[2:].to_owned().map(as_word)),arw([])])])
  let proof = compose(@equal.conv_rule(beta(),begin),compose(iter.safe,@equal.conv_rule(beta(),end)))
  let safe = lemma("enc_fast_blocks_body",f.body(),
    seq([gen(),@simp.pure_rewrite_tac(ths([thm(f.code())])),@logic.beta_goal(),
      @tactics.accept_tac(@equal.conv_rule(beta(),@bool.spec_all(proof)))]))
  let bound = (table : @kernel.Thm,ok : @kernel.Thm) => {
    let one = price(funcs,specs,@kernel.concl(step),steps,table,ok)
    let walk = loop_cost(iter,one,ok,fast=true)
    prepend_bounds(ok,[(begin,@logic.term_of_bound(ok,begin)),(iter.safe,walk)],@logic.term_of_bound(ok,end))
  }
  {safe,bound}
}

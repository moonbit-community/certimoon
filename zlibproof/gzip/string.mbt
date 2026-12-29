// FNAME and FCOMMENT traverse the same extracted loop. The remaining
// number of source bytes serves as both recursion fuel and loop rank.

///|
let string_req = "(zfact : Bool) && \{src_bounds} && \{pos_bounds}"

///|
let scanned = "gzip_string(\{source},\{start},\{pos},(mask : Num))"

///|
let scan_mem : String = stars([src_mem],frame)

///|
fn string_spec() -> FunctionSpec {
  function_spec("string",["src","input","origin","pos","mask","zfact"],
    ["src","word(\{source_len})","word(\{start})","word(\{pos})","word((mask : Num))"],
    0,scan_mem,"gindex(\{scanned})",scan_mem,requires=string_req,ensures="zfact")
}

///|
fn scan_invariant(rank : String) -> String {
  let regs = values(["src","word(\{source_len})","word(\{start})","word(i)","tmp"])
  state_lambda + "vs == NIL && (∃ i : Num, ∃ tmp : Word[32], lc == \{regs} && " +
  "\{string_req} && pos <= i && i <= \{source_len} && \{rank} && " +
  "gzip_nul(\{source_len}-i,input,i) == \{scanned} && \{scan_mem}(h))"
}

///|
fn scan_rank() -> @tactics.Tactic raise {
  seq([strip(),arw([]),exs(["\{source_len}-(i : Num)"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([
      @int.asm_arith_tac,seq([exs(["(i : Num)","(tmp : Word[32])"]),arw([])]),
    ]))])
}

///|
fn prove_scan(f : FunctionSpec) -> Fragment raise {
  let vars = f.vars.map(v => "∀ \{typed(v)}, ").join("")+"∀ fp : \{rty}, "
  let code = @wasm.code_of_wat(role("string").wat)
  let (before,inner,tail) = split_loop(@kernel.rand(@basics.dest_list(code).head().unwrap()))
  let locals = values(f.params)
  let p = state_lambda+"vs == NIL && lc == \{locals} && (\{string_req}) && \{scan_mem}(h)"
  let q = state_lambda+"vs == \{values(["gindex("+scanned+")"])} && (zfact : Bool) && \{scan_mem}(h)"
  let labels = "[\{q},\{q}]"
  let init = scan_invariant("\{source_len}-i < \{source_len}+1")
  let flag = seq([val_words_tac(),have("!(\{pos} == 0)",@int.asm_arith_tac),
    both([@words.thm("word_zx"),@equal.gsym(thm("zbyte"))]),
    arw([thm("gzip_string"),thm("gzip_flag"),thm("gindex")])])
  let enter = fragment("gzip_string_enter",vars,q,p,before,init,labels,[
    seq([val_words_tac(),@int.asm_arith_tac]),
    flag,
    seq([exs([pos]),flag,@int.asm_arith_tac])])
  let i = "(i : Num)"
  let inv = scan_invariant("\{source_len}-i == (r : Num)")
  let dec = scan_invariant("\{source_len}-i < (r : Num)")
  let stop = state_lambda+"vs == NIL && (∃ tmp : Word[32], lc == " +
    values(["src","word(\{source_len})","word(\{start})","word(\{scanned})","tmp"]) +
    " && !(\{scanned} == 0) && (zfact : Bool) && \{scan_mem}(h))"
  let bounds = seq([both([thm("val_ule")]),val_words_tac()])
  let step = seq([bounds,have("\{source_len}-\{i} == SUC(\{source_len}-(\{i}+1))",@int.asm_arith_tac),
    @tactics.pop_assum(t=>both([t,thm("gzip_nul"),@equal.gsym(@words.thm("VAL_EQ_0")),thm("val_byte_zx"),
      @equal.gsym(thm("zbyte"))])),@tactics.pop_assum(t=>both([t]))])
  let body = fragment("gzip_string_step",vars+"∀ r : Num, ",q,inv,@basics.dest_list(inner).to_array(),
    stop,"[\{dec},\{q},\{q}]",[
      seq([bounds,have("\{source_len}-\{i} == 0",@int.asm_arith_tac),
        @tactics.pop_assum(t=>both([t,thm("gzip_nul")])),have("\{scanned} == 0",@int.asm_arith_tac),@tactics.pop_assum(t=>rw([t,thm("gindex")]))]),
      seq([bounds,@int.asm_arith_tac]),
      seq([step,exs(["\{i}+1"]),arw([@equal.gsym(@words.thm("WORD_ADD"))]),@int.asm_arith_tac]),
      seq([step,have("\{scanned} == \{i}+1",@int.asm_arith_tac),
        @tactics.pop_assum(t=>rw([t,@equal.gsym(@words.thm("WORD_ADD"))])),@int.asm_arith_tac]),
    ])
  let scan = body.ranked("gzip_string_loop","r",source_len,init,scan_rank(),scan_rank())
  let end = fragment("gzip_string_exit",vars,q,stop,tail,q,labels,[arw([thm("gindex")])])
  @inflateproof.result_block(enter.then_(scan).then_(end),f,q,locals,
    region("(h : \{heap}) => (\{string_req}) && \{scan_mem}(h)"))
}

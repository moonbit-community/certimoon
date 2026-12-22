///|
let trailer_at = "(endpos : Num)"

///|
let decoded = "(out : List[Word[8]])"

///|
let trailer_result = "gzip_trailer(\{source},\{decoded},\{trailer_at})"

///|
let trailer_full = "\{trailer_at}+8 <= \{source_len}"

///|
let low32 = "gzip_le32(\{source},\{trailer_at})"

///|
let high32 = "gzip_le32(\{source},\{trailer_at}+4)"

///|
fn trailer_parts(a : String,b : String,c : String,d : String) -> Array[String] {
  [cell("work",0,a),cell("work",4,b),cell("work",8,c),cell("work",12,d),
    cell("work",4092,"word(\{trailer_at})"),"gtail((work : Word[32]))"]
}

///|
fn trailer_spec() -> FunctionSpec {
  let before = stars([src_mem]+trailer_parts("x","y","u","v"),frame)
  let after = stars([src_mem]+trailer_parts("word(\{trailer_at}+8)",low32,high32,"word(\{pos})"),frame)
  let pre = "((h0 : \{heap}) => ∃ u : Word[32], ∃ v : Word[32], \{before}(h0))"
  let post = "(if \{trailer_full} { \{after} } else { \{pre} })"
  function_spec("trailer",["src","work","input","out","endpos","pos","x","y","zfact"],
    ["src","word(\{source_len})","work","word(\{pos})","word(LENGTH(\{decoded}))","crc32(\{decoded})"],3,
    pre,"gret(\{trailer_result})",post,
    requires="(zfact : Bool) && \{src_bounds} && \{trailer_at} <= \{source_len}",ensures="zfact")
}

///|
fn trailer_rules() -> Unit raise {
  @inflateproof.prim("gret",
    (
      #|gret(Ok(xs,p)) == (word(LENGTH(xs)) : Word[32]) && gret(Invalid) == word(4294967295) &&
      #|gret(ChecksumMismatch) == word(4294967289) && gret(OutputFull) == word(4294967294) &&
      #|gret(Exhausted) == word(4294967295) && gret(UnsupportedDictionary) == word(4294967293) &&
      #|gret(NeedDictionary(id)) == word(4294967291) && gret(WrongDictionary(id)) == word(4294967290)
    ),on="decodeResult")
  def("gtail","gtail((work : Word[32]),(h : \{heap})) == (∃ ws : List[Word[32]], LENGTH(ws) == 1019 && arr(val(work)+16,ws,h))")
}

///|
fn prove_trailer(f : FunctionSpec) -> @kernel.Thm raise {
  let read_rule = @equal.beta_rule(at("crc_input_slice",["(stack : List[Value])","(lc : List[Value])",
    as_word("src"),source,region("star((cur : \{hprop}),\{frame})"),as_word("j"),"(offset : Num)"]))
  let focus = @equal.once_depth_conv(@logic.focus_region(1))
  let permuted = @equal.conv_rule(@equal.rand_conv(
    @equal.thenc(@equal.rator_conv(focus),@equal.rand_conv(focus))),read_rule)
  @logic.record("gzip_read_word",@bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(permuted)))
  let base = seq([sub_test(source_len,trailer_at,"8"),val_words_tac()])
  let read = seq([base,@int.asm_arith_tac])
  let short = seq([base,have("!(\{trailer_full})",@int.asm_arith_tac),
    arw([thm("gzip_trailer"),thm("gret")]),exs([as_word("u"),as_word("v")]),take_star(),arw(star_rules())])
  let done = seq([base,have(trailer_full,@int.asm_arith_tac),
    arw([thm("gzip_trailer"),thm("gor_zero"),thm("gzip_le32"),@arith.thm("ADD_CLAUSES"),
      @equal.gsym(@words.thm("WORD_ADD"))]),
    @class.cond_cases_tac,take_star(),arw([thm("gret"),@arith.thm("ADD_CLAUSES"),@equal.gsym(@words.thm("WORD_ADD"))]+star_rules())])
  sym_prove("gzip_trailer_body",f.body(),[],[short,read,read,done],
    rules=["gzip_read_word","zselect"]+@logic.step_rules,kind="lemma")
}

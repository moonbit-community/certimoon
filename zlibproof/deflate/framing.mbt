///|
let full = "word(4294967294)"

///|
let dest_bounds = "\{cap} < 2147483648 && val(\{dst})+\{cap} <= 4294967296"

///|
let fvars : Array[String] = ["dst","buf","prefix","work"]

///|
let wid = "(id : Num)"

///|
let store_rules : Array[String] = ["enc_put","enc_copy","enc_select"] + @logic.step_rules

///|
fn cursor(p : String) -> String {
  cell("work",4,"word(LENGTH(\{p}))")
}

///|
fn tail_spec(gzip : Bool) -> FunctionSpec {
  let vars = if gzip { ["crc","n"] } else { ["id"] }
  let args = if gzip { ["crc","n"] } else { ["word(\{wid})"] }
  let n = if gzip { 8 } else { 4 }
  let trailer = if gzip {
    "APPEND(serialise_i32((crc : Word[32])),serialise_i32((n : Word[32])))"
  } else { "store_be32(\{wid})" }
  let ok = "\{pos}+\{n} <= \{cap}"
  let next = "(if \{ok} { APPEND(\{prefix_bytes},\{trailer}) } else { \{prefix_bytes} })"
  let mem = (p : String)=>stars([output(p),cursor(p)],frame)
  function_spec(if gzip { "gtail" } else { "ztail" },fvars+vars+["zfact"],
    ["dst","word(\{pos})","word(\{cap})"]+args+["work"],0,mem(prefix_bytes),
    "if \{ok} { word(\{pos}+\{n}) } else { \{full} }",mem(next),
    requires="(zfact : Bool) && \{dest_bounds} && \{pos} <= \{cap}"+
      (if gzip { "" } else { " && \{wid} < 4294967296" }),ensures="zfact")
}

///|
fn arithmetic_rules() -> Unit raise {
  let w = @words.thm
  let _ = lemma("enc_sub",
    "∀ a : Num, ∀ k : Num, k <= a → word_sub((word(a) : Word[32]),word(k)) == word(a-k)",
    seq([strip(),arw([w("WORD_SUB")])]))
  for k in [8,16,24] {
    let shift = @equal.conv_rule(@calc_num.num_reduce_conv,
      @simp.rewrite_rule(ths([w("VAL_WORD"),w("DIMINDEX_32")]))(
        at("val_jushr",["(x : Word[32])","(word(\{k}) : Word[32])"])))
    @logic.record("enc_shift_\{k}",@bool.gen_all(@simp.rewrite_rule(ths([]))(shift)))
  }
  let _ = lemma("enc_serial",
    "∀ x : Word[32], serialise_i32(x) == [word(val(x)),word(DIV(val(x),256)),word(DIV(val(x),65536)),word(DIV(val(x),16777216))]",
    seq([gen(),rw([@wasm.thm("serialise_i32"),arith("4 == SUC(SUC(SUC(SUC(0))))"),@wasm.thm("le_bytes"),@arith.thm("DIV_DIV")]),calc(),rw([])]))
  let _ = lemma("enc_dest",
    "∀ p : Word[32], ∀ i : Num, val(p)+i < 4294967296 → val(word_add(p,word(i))) == val(p)+i",
    seq([strip(),have("val((word((i : Num)) : Word[32])) == i",seq([val_words_tac()])),
      have("val((p : Word[32])) + val((word((i : Num)) : Word[32])) < 4294967296",@int.asm_arith_tac),
      asimp([thm("val_add_nowrap")])]))
}

///|
fn bytes_rules() -> Array[@kernel.Thm] raise {
  ["enc_shift_8","enc_shift_16","enc_shift_24","enc_serial","store_be32"].map(thm)+[
    @words.thm("word_zx"),@equal.gsym(@words.thm("WORD_ADD")),@lists.thm("LENGTH_APPEND"),
    @lists.thm("LENGTH"),@lists.thm("APPEND"),@equal.gsym(@lists.thm("APPEND_ASSOC")),
    @arith.thm("ADD1"),@equal.gsym(@arith.thm("ADD_ASSOC")),@class.thm("ETA_AX")]+star_rules()
}

///|
fn tail_vcs(gzip : Bool) -> Array[@tactics.Tactic] raise {
  let n = if gzip { 8 } else { 4 }
  let begin = seq([get_fact("enc_sub",[cap,pos]),both([thm("val_ult")]),
    @tactics.first_assum(t=>if @logic.head_name(@kernel.concl(t)) == "=" {
      both([t])
    } else { @tactics.no_tac }),val_words_tac()])
  let short = seq([begin,have("!(\{pos}+\{n} <= \{cap})",@int.asm_arith_tac),
    take_star(),arw(star_rules())])
  let write = seq([begin,get_fact("enc_dest",[dst,pos]),arw([@lists.thm("LENGTH_APPEND"),@lists.thm("LENGTH")]),@int.asm_arith_tac])
  let finish = seq([begin,have("\{pos}+\{n} <= \{cap}",@int.asm_arith_tac),
    take_star(),arw(bytes_rules()),calc(),val_words_tac(),rw([@words.thm("WORD_VAL")]+star_rules())])
  [short]+Array::make(n,write)+[finish]
}

///|
fn prove_tail(f : FunctionSpec) -> @kernel.Thm raise {
  sym_prove(f.code()+"_body",f.body(),[],tail_vcs(f.name=="gtail"),rules=store_rules,kind="lemma")
}

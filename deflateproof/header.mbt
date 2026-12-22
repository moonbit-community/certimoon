///|
let size = "(size : Num)"

///|
let nil = "(NIL : \{bs})"

///|
let dirty : Array[String] = ["m0","m1","m2","m3","m4","m5"]

///|
fn controls(ws : Array[String]) -> Array[String] {
  ws.mapi((i,w)=>cell("work",i*4,w))
}

///|
fn committed(n : String, k : String) -> Array[String] {
  ["word(\{n})","word(\{k})"]+Array::make(4,zero)
}

///|
fn head_mem(p : String,ws : Array[String]) -> String {
  stars([output(p)]+controls(ws),frame)
}

///|
let head_params : Array[String] = ["dst","word(\{cap})","word(\{size})","word(\{wid})","work"]

///|
let head_req = "(zfact : Bool) && \{dest_bounds} && \{wid} < 4294967296 && enc_size(\{size})"

///|
fn header_spec() -> FunctionSpec {
  let len = "if \{cap} < \{size} { 0 } else { \{size} }"
  let data = "(if \{cap} < \{size} { \{nil} } else { enc_head(\{size},\{wid}) })"
  function_spec("header",["dst","buf","size","id","work"]+dirty+["zfact"],head_params,0,
    head_mem(nil,dirty),"if \{cap} < \{size} { \{full} } else { word(\{size}) }",
    head_mem(data,committed("0",len)),requires=head_req,ensures="zfact")
}

///|
fn header_rules() -> Unit raise {
  def("enc_size","enc_size(n) == (n == 0 || n == 2 || n == 6 || n == 10)")
  def("enc_head",
    "enc_head(n,id) == (if n == 10 { store_ghead } else if n == 0 { NIL } else if n == 2 { store_zhead(NONE) } else { CONS(word(120),CONS(word(32),store_be32(id))) })")
  let _ = lemma("enc_size_bound","∀ n : Num, enc_size(n) → n <= 10",
    seq([rw([thm("enc_size")]),@int.arith_tac]))
  let rule = @kernel.inst_rule(@list.List([
    (tm(i32("x1")),tm("(x : Value)")),(tm(i32("y1")),tm("(y : Value)")),
  ]),@bool.spec_all(thm("zselect")))
  let pick = lemma("enc_pick",
    "∀ x : Word[32], ∀ y : Word[32], ∀ c : Word[32], (if c == word(0) { \{i32("y")} } else { \{i32("x")} }) == \{i32("if c == word(0) { y } else { x }")}",
    seq([gen(),@class.bool_cases_tac(tm("(c : Word[32]) == word(0)")),rw([])]))
  @logic.record("enc_select",@bool.gen_all(@simp.rewrite_rule(ths([pick]))(rule)))
}

///|
fn head_joins() -> Array[String] {
  let join = (p : String,extra : String)=>state_lambda+
    "vs == NIL && lc == \{values(head_params)} && (\{head_req} && !(\{cap} < \{size}) && \{extra}) && "+
    head_mem(p,committed("0",size))+"(h)"
  [join(nil,"true"),join(nil,"!(\{size} == 10)"),
    join("([word(120)] : \{bs})","\{size} == 6")]
}

///|
fn return_value() -> @tactics.Tactic raise {
  seq([exs(["(NIL : List[Value])"]),rw([@lists.thm("APPEND")])])
}

///|
fn header_vcs() -> Array[@tactics.Tactic] raise {
  let start = seq([get_fact("enc_size_bound",[size],tac=arw([])),
    both([thm("wasm_bool_zero"),thm("val_ult"),thm("val_uge"),
      arith("∀ x : Num, ∀ y : Num, (x >= y) == !(x < y)")]),val_words_tac(),
    take_star(),arw(star_rules()+[@class.thm("ETA_AX")])])
  let begin = seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("enc_size"),@equal.gsym(@words.thm("VAL_EQ"))]))),
    val_words_tac()])
  let write = seq([begin,@int.asm_arith_tac])
  let finish = seq([@tactics.try_tac(return_value()),take_star(),arw(bytes_rules()+[thm("enc_head"),thm("store_ghead"),thm("store_zhead")]),
    calc(),val_words_tac(),rw([@words.thm("WORD_VAL")]+star_rules())])
  let done = (n : Int)=>seq([begin,@tactics.thenl(
    @tactics.subgoal_then(tm("\{size} == \{n}"),t=>@tactics.subst_all_tac(t)),
    @list.List([@int.asm_arith_tac,finish]))])
  [seq([return_value(),start]),start]+Array::make(10,write)+[done(10),write,done(0),write,write,done(2),done(6)]+Array::make(5,write)+[finish]
}

///|
fn prove_header(f : FunctionSpec) -> @kernel.Thm raise {
  sym_prove("enc_header_body",f.body(),[],header_vcs(),afters=head_joins(),rules=store_rules,kind="lemma")
}

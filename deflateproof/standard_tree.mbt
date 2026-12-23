// The two small tree helpers are independent of the builder's choice of
// weights. A singleton CL alphabet gets a different second symbol.
// Trimming always moves the cursor towards the bottom of its array.

///|
let pad_zero = "word_and((leaf : Word[32]),word(511)) == word(0)"

///|
let pad_addr = "word_add((freq : Word[32]),word_jshl(wasm_bool(\{pad_zero}),word(2)))"

///|
fn pad_spec() -> FunctionSpec {
  let mem = (v : String)=>stars([cell("queue",0,"leaf"),cell(pad_addr,0,v)],frame)
  function_spec("add_cl_leaf",["queue","freq","leaf","old"],["queue","freq"],0,mem("old"),"word(1)",mem("word(1)"))
}

///|
fn prove_pad(f : FunctionSpec) -> @kernel.Thm raise {
  let _ = lemma("enc_cl_pad_address","∀ leaf : Word[32], ∀ freq : Word[32], val(freq)+8 <= 4294967296 → "+
    "val(\{pad_addr}) == val(freq)+(if \{pad_zero} {4} else {0})",
    seq([strip(),get_fact("enc_dest",[as_word("freq"),"4"]),@class.asm_cases_tac(tm(pad_zero)),
      arw([@wasm.thm("wasm_bool")]),@tactics.conv_tac(@words.word_reduce_conv),arw([@words.thm("WORD_ADD_0"),@arith.thm("ADD_CLAUSES")])]))
  sym_prove("enc_add_cl_leaf_body",f.body(),[],[seq([take_star(),arw(star_rules())])],kind="lemma")
}

///|
let trim_req = "LENGTH(\{fast_slots}) <= 286 && (lower : Num) <= LENGTH(slots) && val((lens : Word[32]))+4*LENGTH(slots) <= 4294967296"

///|
let trim_mem = "star(arr(val((lens : Word[32])),\{fast_slots}),\{frame})"

///|
fn trim_spec() -> FunctionSpec {
  let f = function_spec("trim_lengths",["lens","slots","lower"],["lens","word(LENGTH(\{fast_slots}))","word((lower : Num))"],
    0,trim_mem,zero,frame,requires=trim_req)
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "∃ i : Num, args == \{values(["word(i)"])} && (lower : Num) <= i && i <= LENGTH(\{fast_slots}) && \{trim_mem}(h)"
  {..f,post}
}

///|
fn prove_trim(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  let vars = "∀ lens : Word[32], ∀ slots : \{word_list}, ∀ lower : Num, ∀ rp : \{sassn}, ∀ labs : List[\{sassn}], ∀ fp : \{rty}, "
  let lc = ["lens","word(i)","word(lower)"]
  let state = (test_ : String)=>state_lambda+"vs == NIL && (∃ i : Num, \{trim_req} && lower <= i && i <= LENGTH(slots) && (\{test_}) && lc == \{values(lc)} && \{trim_mem}(h))"
  let i = "(i : Num)"
  let ready = state("true")
  let r = "(r : Num)"
  let test_ = seq([both([thm("wasm_bool_zero"),thm("val_ule")]),val_words_tac()])
  let down = seq([test_,get_fact("enc_sub",[r,"1"]),@tactics.pop_assum(t=>both([t])),val_words_tac()])
  let bail = seq([exs([r]),arw([])])
  let read = seq([down,calc(),arw([]),@int.asm_arith_tac])
  let step = seq([down,exs(["\{r}-1"]),arw([]),@int.asm_arith_tac])
  let ops = std_ops(f.name)
  let body = @basics.dest_list(@kernel.rand(ops[0])).to_array()
  let iter = fragment("std_trim_body",vars+"∀ r : Num, ","rp",state("i == r"),body,ready,
    "CONS(\{state("i < r")},labs)",[@int.arith_tac,bail,read,@int.arith_tac,bail,@int.arith_tac,step])
  let project = seq([strip(),arw([]),exs([i]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs([i]),arw([])])]))])
  let run = iter.ranked("std_trim","r","286",ready,project,project)
  let start = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let finish = body_post("(\{f.post})")
  let end_ = fragment("std_trim_result",vars,"rp",ready,ops[1:].to_owned(),finish,"labs",[seq([exs([i]),arw([])])])
  let proof = run.then_(end_).pre(tm(start),seq([strip(),arw([@lists.thm("APPEND_NIL")]),exs(["LENGTH(\{fast_slots})"]),arw([@arith.thm("LE_REFL")])]))
  let lifted = proof.subst([("(labs : List[\{sassn}])","[\{finish}]")])
  proposal_leaf(f,lifted)
}

///|
/// Reinsert the native precondition before pricing the direct call.
fn proposal_leaf(f : FunctionSpec,lifted : Fragment) -> (@kernel.Thm,Fragment) raise {
  let (named,adjusted) = prove_leaf(f,lifted)
  let args = @basics.strip_comb(@kernel.concl(@bool.spec_all(named))).1.to_array()
  let term = @basics.strip_comb(@kernel.concl(adjusted.term)).1.to_array()
  term[3] = args[5]
  let exact = @basics.list_mk_icomb("sl_term",@list.List(term))
  (named,{..adjusted,term:@kernel.eq_mp(@equal.sym(beta()(exact)),adjusted.term)})
}

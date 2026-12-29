// The histogram is a proposal. Values may wrap, but both indices are
// checked by the Wasm before the corresponding updates. The tape is
// borrowed read-only, and the first scratch word holds the fixed price.

///|
let freq_tape = "arr(val(\{fast_tp}),\{workspace_tape})"

///|
let freq_front = "(frontws : \{word_list})"

///|
let freq_end = "(endws : \{word_list})"

///|
let freq_middle = "(bins : \{word_list})"

///|
let freq_size = "(size : Num)"

///|
let freq_req : String = "val(\{order_base})+32768 <= 4294967296 && LENGTH(\{workspace_tape}) == 32768 && "+
  "val(\{fast_tp})+131072 <= 4294967296 && \{freq_size} <= 32768"

///|
let freq_split = "LENGTH(\{freq_front}) == 16 && LENGTH(\{freq_middle}) == 340 && LENGTH(\{freq_end}) == 7836"

///|
fn freq_words(bins : String) -> String {
  "APPEND(\{freq_front},APPEND(\{bins},\{freq_end}))"
}

///|
fn freq_mem(words : String) -> String {
  stars(["arr(val(\{order_base}),\{words})",freq_tape],frame)
}

///|
let freq_vars : Array[String] = ["tp","size","base","tape","frontws","bins","endws"]

///|
fn symbols_spec() -> FunctionSpec {
  let f = function_spec("count_symbols",freq_vars,["tp","word(\{freq_size})","base"],4,
    freq_mem(freq_words(freq_middle)),zero,frame,requires=freq_req+" && "+freq_split)
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "∃ flagw : Word[32], ∃ scratch : \{word_list}, args == \{values(["flagw"])} && LENGTH(scratch) == 8192 && "+
    "HD(scratch) == HD(\{freq_front}) && \{freq_mem(std_scratch)}(h)"
  {..f,post}
}

///|
let freq_zeros = "REPLICATE(340,(word(0) : Word[32]))"

///|
fn frequency_rules() -> Unit raise {
  let w = @words.thm
  let p = order_base
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let more = "∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32], ∀ tp : Word[32], ∀ tape : \{word_list}, ∀ fp : \{rty}, "
  let addr = "word_sub(\{p},word(4294967232))"
  let rest = stars(["arr(val(\{p}),\{freq_front})","arr(val(\{p})+64+1360,\{freq_end})",freq_tape],frame)
  let fill = @equal.beta_rule(at("st_memory_fill_nonempty",[
    addr,as_word(zero),as_word("word(1360)"),v,lc,"words_bytes(\{freq_middle})",region(rest)]))
  let plus = @bool.gen_all(@words.bitblast_rule(tm("\{addr} == word_add(\{p},word(64))")))
  let _ = lemma("enc_freq_clear",more+"∀ frontws : \{word_list}, ∀ bins : \{word_list}, ∀ endws : \{word_list}, "+
    "val(base)+32768 <= 4294967296 && \{freq_split} → sl_triple(st(APPEND(v,\{values([addr,zero,"word(1360)"])}),l,\{region(freq_mem(freq_words(freq_middle)))}),"+
    "[Memory_fill],st(v,l,\{region(freq_mem(freq_words(freq_zeros)))}))",
    seq([strip(),get_fact("enc_dest",[p,"64"]),have("val(\{p})+64+1360 <= 4294967296",@int.asm_arith_tac),@tactics.mp_tac(fill),
      arw([plus,thm("arr_split"),thm("length_words_bytes"),@lists.thm("LENGTH_REPLICATE"),w("word_zx"),w("VAL_WORD_0"),
        @class.thm("ETA_AX")]),val_words_tac(),calc(),arw([thm("arr"),thm("enc_zero_heads")]+star_rules()),calc(),rw(star_rules())]))
  let i = "(i : Num)"
  let where_ = "word_add(\{fast_tp},word(4*\{i}))"
  let mem = region(freq_mem(std_scratch))
  let load = @equal.beta_rule(at("st_arr_load_offset",[v,lc,fast_tp,workspace_tape,
    region(order_mem(std_scratch)),as_word("word(\{i})"),"0","0"]))
  let _ = lemma("enc_freq_token",more+"∀ scratch : \{word_list}, ∀ i : Num, "+
    "val(tp)+131072 <= 4294967296 && LENGTH(tape) == 32768 && i < 32768 → "+
    "sl_triple(st(APPEND(v,\{values([where_])}),l,\{mem}),[Load(T_i32,NONE,0,0)],st(APPEND(v,\{values(["EL(i,tape)"])}),l,\{mem}))",
    seq([strip(),@tactics.mp_tac(load),arw([@class.thm("ETA_AX"),w("word_jshl"),w("VAL_WORD"),w("DIMINDEX_32")]+star_rules()),calc(),
      have("\{i} < 4294967296",@int.asm_arith_tac),asimp([w("WORD_SHL_WORD"),@arith.thm("MOD_LT"),@arith.thm("ADD_CLAUSES")]),calc(),arw(star_rules())]))
  let _ = lemma("enc_freq_first","∀ a : \{word_list}, ∀ b : \{word_list}, LENGTH(a) == 16 → HD(APPEND(a,b)) == HD(a)",
    seq([@lists.list_induct_tac,rw([@lists.thm("LENGTH"),@lists.thm("APPEND"),@lists.thm("HD"),arith("!(0 == 16)")])]))
}

///|
fn freq_state(test_ : String) -> String {
  let regs = ["word_add(tp,word(4*i))","word(size-i)","base","t3","t4","t5","t6"]
  state_lambda+"vs == NIL && (∃ i : Num, ∃ scratch : \{word_list}, "+emit_hidden([3,4,5,6])+
    "\{freq_req} && i <= size && (\{test_}) && lc == \{values(regs)} && LENGTH(scratch) == 8192 && "+
    "HD(scratch) == HD(\{freq_front}) && \{freq_mem(std_scratch)}(h))"
}

///|
fn freq_witness() -> @tactics.Tactic {
  g=>{
    for (_,a) in g.0 {
      let t = @kernel.concl(a)
      if @logic.head_name(t)=="star" {
        let arr = @basics.find_term(x=>@logic.args_of(x,"arr",2) is Some(_) &&
          @basics.aconv(@kernel.rand(@kernel.rator(x)),tm("val(\{order_base})")),t)
        return @tactics.exists_tac(@kernel.rand(arr))(g)
      }
    }
    raise Failure("missing histogram")
  }
}

///|
fn symbols_loop(f : FunctionSpec) -> Fragment raise {
  let ops = std_ops(f.name)
  let body = @basics.dest_list(@kernel.rand(ops[9])).to_array()
  let vars = freq_vars.map(x=>"∀ \{typed(x)}, ").join("")+"∀ fp : \{rty}, ∀ labs : List[\{sassn}], "
  let finish = body_post("(\{f.post})")
  let i = "(i : Num)"
  let w = @words.thm
  let open_ = seq([both([thm("wasm_bool_zero"),thm("val_uge"),@equal.gsym(w("VAL_EQ")),
    arith("∀ x : Num, ∀ y : Num, (x >= y) == !(x < y)")]),val_words_tac(),both([])])
  let limit = seq([calc(),arw([thm("enc_update_length")]),@int.asm_arith_tac])
  let saved = [16,304].map(n=>arith("∀ j : Num, 0 < j+\{n}"))
  let keep = seq([freq_witness(),calc(),asimp([thm("enc_update_length"),thm("enc_scratch_saved")]+saved),@int.asm_arith_tac])
  let j = "(i' : Num)"
  let k = "(i'' : Num)"
  let hit = (idx : String)=>seq([exs([idx]),freq_witness(),calc(),asimp([thm("enc_update_length"),thm("enc_scratch_saved")]+saved),open_,@int.asm_arith_tac])
  let leave = seq([return_value(),exs([values([zero])]),arw([]),exs([as_word(zero)]),keep])
  let step = seq([get_fact("enc_sub",[rank,"1"]),
    have("4*(\{k}+1) == 4*\{k}+4 && \{freq_size}-(\{k}+1) == \{rank}-1",@int.asm_arith_tac),@logic.split_conjs(),
    exs(["\{k}+1","(scratch'' : \{word_list})"]),arw([@equal.gsym(w("WORD_ADD_ASSOC")),@equal.gsym(w("WORD_ADD"))]),@int.asm_arith_tac])
  let end_ = seq([exs([i,std_scratch]),rw([]),@tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first_assum(t=>@tactics.first(@list.List([@tactics.accept_tac(t),g=>@tactics.accept_tac(@equal.sym(t))(g)])))])
  let active = "size-i == r && i < size"
  let checks = [seq([open_,@int.asm_arith_tac]),leave,hit(i),limit,limit,leave,hit(j),limit,limit,hit(k),hit(j),@int.arith_tac,step,end_]
  let iter = fragment("std_symbols_step",vars+"∀ r : Num, ",finish,freq_state("size-i == r"),body,freq_state("true"),
    "CONS(\{freq_state("size-i < r")},labs)",checks,rules=["enc_freq_token"]+@logic.step_rules,
    afters=[freq_state(active+" && val(t3) < 286"),freq_state(active),freq_state(active+" && val(t3) < 30")])
  let project = seq([strip(),arw([]),exs(["\{freq_size}-\{i}"]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs([i,std_scratch]+[3,4,5,6].map(j=>as_word("t\{j}"))),arw([])])]))])
  iter.ranked("std_symbols","r",freq_size,freq_state("true"),project,project)
}

///|
fn prove_symbols(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  frequency_rules()
  let run = symbols_loop(f)
  let ops = std_ops(f.name)
  let vars = freq_vars.map(x=>"∀ \{typed(x)}, ").join("")+"∀ fp : \{rty}, ∀ labs : List[\{sassn}], "
  let finish = body_post("(\{f.post})")
  let p = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let initial = join_state(f.params+Array::make(4,zero),freq_req+" && "+freq_split,freq_mem(freq_words(freq_middle)))
  let ready = freq_state("true")
  let lens = [@lists.thm("LENGTH_REPLICATE"),@lists.thm("LENGTH_APPEND"),thm("enc_update_length")]
  let access = seq([arw(lens),calc(),arw([]),@int.asm_arith_tac])
  let enter = seq([exs(["0"]),freq_witness(),calc(),
    asimp(lens+[thm("enc_scratch_saved"),thm("enc_freq_first"),arith("0 < 272"),
      @arith.thm("SUB_0"),@words.thm("WORD_ADD_0")]),calc(),arw([]),@int.asm_arith_tac])
  let init = fragment("std_symbols_clear",vars,finish,initial,ops[:9].to_owned(),ready,"labs",
    [access,enter],rules=["enc_freq_clear","enc_scratch_store"]+@logic.step_rules)
  let one = seq([exs(["(i : Num)"]),freq_witness(),calc(),asimp(lens+[thm("enc_scratch_saved"),arith("0 < 304")])])
  let ret = seq([freq_witness(),arw([])])
  let end_ = fragment("std_symbols_end",vars,finish,ready,ops[10:].to_owned(),finish,"labs",
    [access,one,one,ret],rules=["enc_scratch_store"]+@logic.step_rules,afters=[ready])
  let proof = init.subst([]).then_(run).then_(end_.subst([])).pre(tm(p),seq([strip(),arw([@lists.thm("APPEND")])]))
  let lifted = proof.subst([("(labs : List[\{sassn}])","[\{finish}]")])
  proposal_leaf(f,lifted)
}

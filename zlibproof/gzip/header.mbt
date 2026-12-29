///|
let src_mem = "pts(val((src : Word[32])),(input : List[Word[8]]))"

///|
let source_len = "LENGTH(\{source})"

///|
let start = "(origin : Num)"

///|
let pos = "(pos : Num)"

///|
let src_bounds = "\{source_len} < 2147483648 && val((src : Word[32]))+\{source_len} <= 4294967296"

///|
let pos_bounds = "\{start}+10 <= \{pos} && \{pos} <= \{source_len}"

///|
let checked = "gzip_checked(\{source},\{start},\{pos},(nhead : Num))"

///|
let gate_word = "ggate((nw : Word[32]),(nt : Word[32]))"

///|
fn framing_specs() -> Array[FunctionSpec] {
  let mem = stars([src_mem],frame)
  let vs = ["src","input","origin","zfact"]
  let args = ["src","word(\{source_len})","word(\{start})"]
  let req = "(zfact : Bool) && \{src_bounds} && "
  let span = "gzip_count(\{source},\{start},\{pos})"
  let digest = "crc32(take((nhead : Num),drop(\{start},\{source})))"
  [
    function_spec("gate",["nw","nt","zfact"],["nw","nt"],0,frame,gate_word,frame,
      requires="zfact",ensures="zfact"),
    function_spec("fixed",vs,args,1,mem,"gindex(gzip_fixed(\{source},\{start}))",mem,
      requires=req+"\{start} <= \{source_len}",ensures="zfact"),
    function_spec("count",vs+["pos"],["src","word(\{start})","word(\{pos})"],0,mem,
      "word(\{span})",mem,requires=req+pos_bounds,ensures="zfact"),
    function_spec("check",vs+["pos","nhead"],["src",args[1],"word(\{pos})","word((nhead : Num))",digest],0,
      mem,"gheader(\{checked})",mem,requires=req+pos_bounds+" && nhead <= LENGTH(input)",ensures="zfact"),
  ]
}

///|
fn header_rules() -> Unit raise {
  def("gindex","gindex(i) == (if i == 0 { word(4294967295) } else { word(i) } : Word[32])")
  def("ggate","\{gate_word} == (if val(nw) < 4096 || val(nt) < 8192 { word(4294967292) } else { word(0) } : Word[32])")
  @inflateproof.prim("gheader",
    (
      #|gheader(Ok(xs,p)) == (word(p) : Word[32]) &&
      #|gheader(Invalid) == word(4294967295) && gheader(ChecksumMismatch) == word(4294967289) &&
      #|gheader(OutputFull) == word(4294967294) && gheader(Exhausted) == word(4294967295) &&
      #|gheader(UnsupportedDictionary) == word(4294967295) &&
      #|gheader(NeedDictionary(id)) == word(4294967295) && gheader(WrongDictionary(id)) == word(4294967295)
    ),on="decodeResult")
  let _ = lemma("gzero","∀ k : Num, k < 4294967296 → (((word(k) : Word[32]) == word(0)) == (k == 0))",
    seq([strip(),rw([@equal.gsym(@words.thm("VAL_EQ_0"))]),val_words_tac(),rw([])]))
  let _ = lemma("gor_zero",
    "∀ p : Bool, ∀ q : Bool, (word_or(wasm_bool(p),wasm_bool(q)) == word(0)) == (!p && !q)",
    seq([gen(),@class.bool_cases_tac(tm("(p : Bool)")),@class.bool_cases_tac(tm("(q : Bool)")),
      rw([@wasm.thm("wasm_bool")]),@tactics.conv_tac(@words.word_reduce_conv),rw([])]))
  let _ = lemma("gindex_sign","∀ i : Num, i < 2147483648 → (word_ilt(gindex(i),word(0)) == (i == 0))",
    seq([strip(),rw([thm("gindex")]),@class.cond_cases_tac,asimp([thm("zsmall_sign")]),
      @tactics.conv_tac(@words.word_reduce_conv),arw([])]))
}

///|
fn head_basics() -> @tactics.Tactic raise {
  seq([val_words_tac(),both([@arith.thm("ADD_CLAUSES"),thm("zhalf"),thm("val_uge"),
    thm("val_byte_zx"),@equal.gsym(thm("zbyte"))]),val_words_tac()])
}

///|
fn return_value() -> @tactics.Tactic raise {
  seq([exs(["(NIL : List[Value])"]),rw([@lists.thm("APPEND")]),calc(),rw([])])
}

///|
fn prove_fixed(f : FunctionSpec) -> @kernel.Thm raise {
  let magic = lemma("gbyte_test",
    "∀ x : Word[8], ∀ k : Num, k < 4294967296 → (((word_zx(x) : Word[32]) == word(k)) == (val(x) == k))",
    seq([strip(),rw([@equal.gsym(@words.thm("VAL_EQ")),thm("val_byte_zx")]),val_words_tac(),rw([])]))
  let tests = [31,139,8].map(k =>
    @bool.gen(tm("(x : Word[8])"),@bool.mp(specialize(magic,["(x : Word[8])","\{k}"]),arith("\{k} < 4294967296"))))
  let size = "\{start}+12+gzip_le16(\{source},\{start}+10)"
  let a = sub_test(source_len,start,"10")
  let b = sub_test(source_len,start,"12")
  let read = seq([a,val_words_tac(),@int.asm_arith_tac])
  let extra = seq([b,val_words_tac(),@int.asm_arith_tac])
  let valid = "\{start}+10 <= \{source_len}"
  let xlen = "\{start}+12 <= \{source_len}"
  let norm = seq([
    a,val_words_tac(),both(tests + [thm("val_uge"),thm("val_byte_zx"),@equal.gsym(thm("zbyte")),
      arith("∀ a : Num, ∀ b : Num, (a >= b) == !(a < b)")]),val_words_tac(),
    both([thm("zhalf"),@words.thm("word_zx"),@equal.gsym(thm("zbyte")),
      arith("∀ a : Num, a+11 == a+10+1"),@equal.gsym(thm("gzip_le16"))]),
  ])
  let finish = seq([
    arw([thm("gzip_fixed"),thm("gzip_flag"),thm("gindex"),@equal.gsym(@words.thm("WORD_ADD"))]),
    calc(),arw([]),
  ])
  let ok = seq([norm,have(valid,@int.asm_arith_tac)])
  let bad = seq([ok,return_value(),finish])
  let bound = seq([ok,b,have(xlen,@int.asm_arith_tac),
    get_fact("zword_sub",[source_len,start]),@inflateproof.use_words(),
    get_fact("zword_sub",["\{source_len}-\{start}","12"]),@inflateproof.use_words(),
    both([thm("val_ugt"),thm("gzip_le16")]),
    @tactics.assume_tac(at("zbyte_bound",[source,"\{start}+10"])),
    @tactics.assume_tac(at("zbyte_bound",[source,"\{start}+10+1"])),
    val_words_tac(),both([@equal.gsym(thm("gzip_le16"))])])
  sym_prove("gzip_fixed_body",f.body(),[],[
    seq([norm,have("!(\{valid})",@int.asm_arith_tac),return_value(),finish]),
    read,bad,read,bad,read,bad,read,bad,read,
    seq([ok,have("!(\{start}+10 == 0)",@int.asm_arith_tac),return_value(),finish]),
    seq([ok,b,have("!(\{xlen})",@int.asm_arith_tac),return_value(),finish]),
    extra,extra,
    seq([bound,have("!(\{size} <= \{source_len})",@int.asm_arith_tac),return_value(),finish]),
    seq([bound,have("\{size} <= \{source_len}",@int.asm_arith_tac),have("!(\{size} == 0)",@int.asm_arith_tac),finish]),
  ],kind="lemma")
}

///|
fn prove_header(f : FunctionSpec) -> @kernel.Thm raise {
  let read = seq([val_words_tac(),@int.asm_arith_tac])
  let select = ["zselect"] + @logic.step_rules
  match f.name {
    "fixed" => prove_fixed(f)
    "gate" => sym_prove("gzip_gate_body",f.body(),[],[
      seq([rw([thm("ggate"),thm("gor_zero"),thm("val_ult")]),val_words_tac(),
        @tactics.repeat_tac(@class.cond_cases_tac),arw([]),@int.asm_arith_tac])
    ],rules=select,kind="lemma")
    "count" => sym_prove("gzip_count_body",f.body(),[],[read,
      seq([head_basics(),rw([thm("gzip_count"),thm("gzip_flag"),thm("zbyte"),@words.thm("word_zx")]),
        have("\{start} <= \{pos}",@int.asm_arith_tac),asimp([thm("zword_sub")]),
        @class.cond_cases_tac,arw([])])
    ],rules=select,kind="lemma")
    _ => {
      let ready = seq([sub_test(source_len,pos,"2"),val_words_tac(),
        have("!(\{pos} == 0)",@int.asm_arith_tac),
        get_fact("gzero",["(nhead : Num)"]),@tactics.pop_assum(t=>both([t])),
        both([thm("zhalf"),@equal.gsym(thm("zbyte")),@equal.gsym(thm("gzip_le16"))])])
      let finish = seq([arw([thm("gzip_checked"),thm("gzip_hcrc"),thm("gheader"),
          @equal.gsym(@words.thm("WORD_ADD"))]),calc(),arw([])])
      let full = seq([ready,have("\{pos}+2 <= \{source_len}",@int.asm_arith_tac)])
      let bound = seq([sub_test(source_len,pos,"2"),read])
      sym_prove("gzip_check_body",f.body(),[],[
        seq([ready,return_value(),finish]),
        seq([ready,have("!(\{pos}+2 <= \{source_len})",@int.asm_arith_tac),return_value(),finish]),
        bound,bound,seq([full,return_value(),finish]),seq([full,finish])],kind="lemma")
    }
  }
}

// A request exposes exactly the first scratch word. The other 1021 words
// stay private, as they are after a raw decoder call.

///|
let requested = "word(adler_trailer(\{source},2))"

///|
let dict_hash = "(if \{has} == word(0) { word(0) } else { word(adler32(\{seed})) } : Word[32])"

///|
let validated = "\{dict_limits} && \{need} && !(LENGTH(\{source}) < 6)"

///|
fn id_slot(x : String) -> String {
  stars([cell("work",8,x)],"zremaining((work : Word[32]))")
}

///|
fn check_spec() -> FunctionSpec {
  let mem = stars(["pts(val(src),input)","pts(val(dst),buf)",cell("work",0,"m0"),cell("work",4,"m1"),
    cell("work",8,"m2"),"zremaining(work)"]+headers(),frame)
  let before = "((h0 : \{heap}) => ∃ m2 : Word[32], \{mem}(h0))"
  function_spec("check_dict",dict_vars+["has"],["src","work","has",dict_hash],1,
    before,"zid_result(\{source},\{seed},\{has})",memory(original+["!\{id_ok}"],frame),
    requires=validated,ensures=validated)
}

///|
fn id_layout() -> Unit raise {
  let ws = "(ws : List[Word[32]])"
  let words = "arr(val((work : Word[32]))+12,\{ws})"
  let ctx = "(rest : \{hprop})"
  let vars = "∀ work : Word[32], ∀ rest : \{hprop}, ∀ h : \{heap}, "
  def("zremaining","zremaining((work : Word[32]),(h : \{heap})) == (∃ ws : List[Word[32]], LENGTH(ws) == 1021 && \{words}(h))")
  let _ = lemma("zremaining_star",
    vars+"star(zremaining(work),rest,h) == (∃ ws : List[Word[32]], LENGTH(ws) == 1021 && star(\{words},rest,h))",
    seq([rw([thm("star"),thm("zremaining")]),@meson.meson_tac(ths([]))]))
  let tail = "star(\{id_slot("m2")},\{ctx},h)"
  let _ = lemma("zroom_head",
    vars+"star(zroom(work),rest,h) == (∃ m2 : Word[32], \{tail})",
    seq([
      gen(),rw([thm("zroom_star"),thm("star_assoc")]),
      @tactics.conv_tac(@equal.rand_conv(@equal.rand_conv(@equal.abs_conv(
        @equal.rator_conv(@logic.focus_region(1)))))),
      rw([thm("zremaining_star")]),
      @tactics.thenl(@tactics.eq_tac,@list.List([
        seq([
          strip(),
          have("∃ x : Word[32], ∃ t : List[Word[32]], \{ws} == CONS(x,t)",
            seq([@tactics.match_mp_tac(thm("nonempty_cons")),arw([]),calc()])),
          @tactics.pop_assum(t=>@tactics.strip_assume_tac(t)),@logic.subst_only("ws"),
          exs([as_word("x"),"(t : List[Word[32]])"]),
        ]),
        seq([strip(),exs(["CONS((m2 : Word[32]),\{ws})"])]),
      ])),
      both([@lists.thm("LENGTH"),thm("arr_cons"),arith("∀ a : Num, a+8+4 == a+12")]),
      take_star(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac,
    ]))
  let piece = (slot : String) => stars(["a","b","c","d",slot],"rest")
  let _ = lemma("zroom_id",
    vars+"∀ a : \{hprop}, ∀ b : \{hprop}, ∀ c : \{hprop}, ∀ d : \{hprop}, \{piece("zroom(work)")}(h) == (∃ m2 : Word[32], \{piece(id_slot("m2"))}(h))",
    seq([gen(),@tactics.conv_tac(@equal.once_depth_conv(@logic.focus_region(4))),
      rw([thm("zroom_head")]),rw(star_rules())]))
  def("zidmeta",
    "zidmeta(\{as_word("nw")},\{as_word("work")},\{as_word("m0")},\{as_word("m1")},(pending : Bool),\{source}) == (if pending { \{stars([cell("work",0,"m0"),cell("work",4,"m1")],id_slot(requested))} } else { zmeta(nw,work,m0,m1) })")
  let dest = "(dest : \{bs})"
  let outside = "zoutside((outside : \{heap}))"
  let m = "(m : \{@inflateproof.mem_type})"
  let req = "(pending : Bool)"
  let image = (data : String) => "zlib_dict_placed(\{as_word("src")},\{as_word("dst")},\{as_word("work")},\{source},\{data},\{as_word("nw")},\{as_word("m0")},\{as_word("m1")},\{as_word("dp")},\{seed},\{req},(outside : \{heap}),\{m})"
  let mem = (data : String) => memory([data,"m0","m1",req],dict_frame(outside))
  def("zlib_dict_placed","\{image("(buf : "+bs+")")} == \{mem("buf")}(heap_of(m))")
  let _ = lemma("zlib_dict_mem_placement",
    dict_vars.map(v=>"∀ \{@inflateproof.typed(v)}, ").join("")+
    "∀ pending : Bool, ∀ dest : \{bs}, ∀ outside : \{heap}, ∀ m : \{@inflateproof.mem_type}, LENGTH(dest) == LENGTH(buf) → (\{mem(dest)}(heap_of(m)) == \{image(dest)})",
    seq([strip(),arw([thm("zlib_dict_placed")])]))
}

///|
fn prove_check(f : FunctionSpec) -> @kernel.Thm raise {
  let read = at("st_load_byte_offset",["(v : List[Value])","(l : List[Value])",as_word("src"),source,
    "(fp : \{rty})",as_word("word(0)"),"0","(i : Num)"])
  @logic.record("zid_read",@bool.gen_all(@simp.rewrite_rule(ths([@words.thm("WORD_ADD_0"),
    thm("zval"),arith("0 < 4294967296"),@arith.thm("ADD_CLAUSES")]))(read)))
  let w = @words.thm
  let byte = (k : Int) => "word_zx(EL(\{k},\{source}))"
  let x = (k : Int) => "word_jshl(\{byte(k)},word(\{(5-k)*8}))"
  let data = "word_add(\{byte(5)},word_add(word_add(\{x(2)},\{x(3)}),\{x(4)}))"
  let pack = lemma("zid_pack","∀ input : \{bs}, (\{data} : Word[32]) == \{requested}",
    seq([rw([w("word_jshl"),w("word_zx"),@equal.gsym(w("WORD_ADD")),w("WORD_SHL_WORD"),
      w("VAL_WORD"),w("DIMINDEX_32"),thm("adler_trailer"),thm("zbyte")]),calc(),
      rw([arith("∀ a : Num, ∀ b : Num, ∀ c : Num, ∀ d : Num, d+(16777216*a+65536*b+256*c) == 16777216*a+65536*b+256*c+d")])]))
  let or_zero = lemma("zid_or",
    "∀ p : Bool, ∀ q : Bool, (word_or(wasm_bool(p),wasm_bool(q)) == word(0)) == (!p && !q)",
    seq([gen(),@class.bool_cases_tac(tm("(p : Bool)")),@class.bool_cases_tac(tm("(q : Bool)")),
      rw([@wasm.thm("wasm_bool")]),@tactics.conv_tac(@words.word_reduce_conv),rw([])]))
  let decision = lemma("zid_decision",
    "∀ input : \{bs}, ∀ seed : \{bs}, ∀ has : Word[32], (word_or(wasm_bool(has == word(0)),wasm_bool(!(\{requested} == \{dict_hash}))) == word(0)) == \{id_ok}",
    seq([gen(),@class.asm_cases_tac(tm("\{has} == word(0)")),arw([or_zero,thm("ztag_equal"),thm("zid_ok")])]))
  let load = seq([val_words_tac(),@int.asm_arith_tac])
  let prepare = seq([val_words_tac(),both([@arith.thm("ADD_CLAUSES"),pack,decision])])
  let reject = seq([
    prepare,take_star(),@class.asm_cases_tac(tm("\{has} == word(0)")),
    arw([thm("zidmeta"),thm("zid_result")]+star_rules()),
  ])
  let accept = seq([
    prepare,both([thm("zneed"),thm("zheader_valid")]),@logic.split_conjs(),
    @tactics.mp_tac(at("zwindow_word",["EL(0,\{source})"])),
    arw([@equal.gsym(thm("zbyte"))]),strip(),
    arw([thm("zid_result"),thm("zwindow"),thm("zidmeta"),thm("zmeta"),thm("star_assoc"),thm("zroom_id")]),
    exs([as_word("m2")]),arw(star_rules()),
  ])
  sym_prove("zlib_check_dict_body",f.body(),[],[load,load,load,load,reject,load,accept],rules=["zid_read","zselect"]+@logic.step_rules,kind="lemma")
}

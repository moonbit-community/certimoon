///|
fn header_vcs() -> Array[@tactics.Tactic] raise {
  let input = "(input : \{bs})"
  let len = "LENGTH(\{input})"
  let first = "zbyte(\{input},0)"
  let conds = [
    "!(2 <= \{len})",
    "2 <= \{len}",
    "DIV(\{first},16) <= 7",
    "!(DIV(\{first},16) <= 7)",
  ]
  let basic = seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([
          thm("val_ult"),
          thm("val_ugt"),
          arith("∀ x : Num, ∀ y : Num, (x > y) == (y < x)"),
          thm("zhalf"),
          @equal.gsym(@words.thm("VAL_EQ_0")),
          @equal.gsym(@words.thm("VAL_EQ")),
          thm("val_rem_u"),
          thm("zmask_15"),
          thm("zmask_1"),
          thm("zshr_4"),
          thm("zshr_5"),
          thm("val_byte_zx"),
          @equal.gsym(thm("zbyte")),
        ]),
      ),
    ),
    @tactics.assume_tac(at("zbyte_bound", [input, "0"])),
    @tactics.assume_tac(at("zbyte_bound", [input, "1"])),
    val_words_tac(),
    both([@arith.thm("ADD_CLAUSES"), thm("zlow")]),
    val_words_tac(),
    both([arith("∀ x : Num, ∀ y : Num, y+256*x == 256*x+y")]),
  ])
  let simplify = ["zhead","zready","zearly","zheader_valid","has_dictionary","zmember_ret","zkind"].map(thm)
  let err = (k : Int32) => {
    let cs = if k == 0 {
      []
    } else if k == 1 {
      [0]
    } else if k == 3 {
      [1, 3]
    } else if k > 3 {
      [1, 2]
    } else {
      [1]
    }
    seq(
      [basic] +
      cs.map(i => have(conds[i], @int.asm_arith_tac)) +
      [
        arw(simplify),calc(),arw([]),exs(["(NIL : List[Value])"]),rw([@lists.thm("APPEND")]),
        @int.asm_arith_tac,
      ],
    )
  }
  let read = seq([basic, @int.asm_arith_tac])
  let start = seq([
    basic,
    have(conds[1], @int.asm_arith_tac),
    have(conds[2], @int.asm_arith_tac),
    @tactics.mp_tac(at("zwindow_word", ["EL(0,\{input})"])),
    arw([@equal.gsym(thm("zbyte"))]),
    strip(),
    arw(simplify+[thm("zwindow"),@equal.gsym(thm("zbyte"))]),
    @int.asm_arith_tac,
  ])
  [
    err(0),
    err(1),
    read,
    err(2),
    read,
    err(3),
    read,
    read,
    read,
    err(4),
    read,
    err(5),
    read,
    start,
  ]
}

///|
fn head_rules() -> Unit raise {
  let vars = "∀ input : \{bs}, ∀ size : Num, "
  let ok = lemma(
    "zready_bounds", vars + "zready(input,size) → 2 <= LENGTH(input) && zwindow(input) <= 32768",
    seq([
      rw(["zready","zheader_valid","zwindow"].map(thm)),strip(),
      @tactics.mp_tac(at("zwindow_word",["EL(0,\{source})"])),
      arw([@equal.gsym(thm("zbyte"))]),
      strip(),arw([]),
    ]),
  )
  let _ = lemma(
    "zhead_sign",vars + "word_ilt(zhead(input,size),word(0)) == !zready(input,size)",
    seq([
      gen(),
      rw([thm("zhead")]),
      @tactics.thenl(@class.cond_cases_tac,@list.List([
        seq([
          arw([]),@tactics.match_mp_tac(thm("zsmall_sign")),
          @tactics.mp_tac(specialize(ok,[source,"(size : Num)"])),arw([]),@int.asm_arith_tac,
        ]),
        seq([
          arw([thm("zearly")]),@tactics.repeat_tac(@class.cond_cases_tac),
          arw([thm("zmember_ret"),thm("zkind")]),calc(),rw([]),@tactics.conv_tac(@words.word_reduce_conv),rw([]),
        ]),
      ])),
    ]),
  )
}

///|
fn prove_header(f : FunctionSpec) -> @kernel.Thm raise {
  sym_prove("zlib_header_body",f.body(),[],header_vcs(),kind="lemma")
}

///|
fn prove_trailer(f : FunctionSpec) -> @kernel.Thm raise {
  let fr = region("star((count_cell : \{hprop}),star((cursor_cell : \{hprop}),\{frame}))")
  let load = @equal.beta_rule(
    at("st_load_byte_offset", [
      "(v : List[Value])",
      "(l : List[Value])",
      "(src : Word[32])",
      "(input : \{bs})",
      fr,
      "(j : Word[32])",
      "0",
      "(off : Num)",
    ]),
  )
  let focus = @equal.once_depth_conv(@equal.thenc(
    @logic.focus_region(1),@equal.rand_conv(@logic.focus_region(1)),
  ))
  let load = @equal.conv_rule(
    @equal.rand_conv(
      @equal.thenc(@equal.rator_conv(focus), @equal.rand_conv(focus)),
    ),
    load,
  )
  @logic.record(
    "zload",
    @bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(load)),
  )
  let payload = "(raw : MemberResult)"
  let end = "zpos(\{payload})"
  let enough = "\{end}+4 <= LENGTH(\{source})"
  let bounds = seq([
    both([thm("zraw_fits")]),@logic.split_conjs(),
    have("!(val((nw : Word[32])) < 4096)",@int.asm_arith_tac),
    have("\{end} <= LENGTH(\{source})",@int.asm_arith_tac),
    sub_test("LENGTH(\{source})",end,"4"),
    val_words_tac(),
  ])
  let read = seq([bounds,@int.asm_arith_tac])
  let reduce = [
    "zmember","zframed","zmember_ret","zexpected","zcount","zfits","zmeta","zkind","zout","zpos",
  ].map(thm)+[@lists.thm("REVERSE_REVERSE")]
  let fail = seq([
    bounds,have("!(\{enough})",@int.asm_arith_tac),
    arw(reduce),calc(),arw(reduce),
    close_cursor(payload,["zdata(buf,zout(\{payload}))",as_word("m0"),as_word("m1")]),
  ])
  let w = @words.thm
  let pack = [
    w("word_jshl"),w("word_zx"),@equal.gsym(w("WORD_ADD")),
    w("WORD_SHL_WORD"),w("VAL_WORD"),w("DIMINDEX_32"),
    thm("adler_trailer"),thm("zbyte"),
  ]
  let finish = seq([
    bounds,have(enough,@int.asm_arith_tac),
    arw(reduce),calc(),arw(reduce),
    @tactics.mp_tac(at("zfront_put",[
      as_word("work"),
      stars([
        "pts(val((src : Word[32])),\{source})",
        "pts(val((dst : Word[32])),zdata(buf,zout(\{payload})))",
        cell("work",0,"word(\{end}+4)"),
        cell("work",4,"word(adler_trailer(\{source},\{end}))"),
      ]+headers(),frame),
      "(h : \{heap})",as_word("word(\{end})"),
    ])),
    @tactics.thenl(@tactics.ants_tac,@list.List([
      seq([take_star(),arw(pack),calc(),arw(star_rules()+[
        @arith.thm("ADD_CLAUSES"),
        arith("∀ a : Num, ∀ b : Num, ∀ c : Num, ∀ d : Num, d+(16777216*a+65536*b+256*c) == 16777216*a+65536*b+256*c+d"),
      ])]),
      arw(star_rules()),
    ])),
  ])
  sym_prove("zlib_trailer_body",f.body(),[],[fail,read,read,read,read,finish],rules=["zload"]+@logic.step_rules,kind="lemma")
}

// RFC 1950 framing, including the two early exits before any byte load.

///|
fn initial_locals() -> String {
  values(reg_vars + Array::make(23, zero))
}

///|
fn member_pre() -> String {
  state_lambda +
  "vs == NIL && lc == \{initial_locals()} && (\{limits}) && \{memory(original,frame)}(h)"
}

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
  let simplify = [thm("zmember"), thm("zheader_valid"), thm("has_dictionary")]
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
        arw(simplify),
        take_star(),
        arw(
          [
            "zmember_ret", "zexpected", "zcount", "zout", "zpos", "zkind", "zfits",
            "zdata", "zrest",
          ].map(thm) +
          [
            @arith.thm("LE_0"),
            @lists.thm("LENGTH"),
            @lists.thm("REVERSE"),
            @lists.thm("APPEND"),
          ],
        ),
        calc(),
        arw([]),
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
    take_star(),
    arw([thm("zmeta"), thm("star_assoc"), thm("zroom_open")]),
    strip(),
    witnesses({
      "i": "2",
      "p": "16",
      "b": "0",
      "hist": "(NIL : \{bs})",
      "fuel": "8*\{len}-16",
      "last": "0",
      "mode": "0",
      "ll": "(NIL : \{ns})",
      "dl": "(NIL : \{ns})",
    }),
    take_star(),
    arw(
      simplify +
      [
        thm("initial_state"),
        thm("zbooks"),
        thm("le_bits"),
        thm("zwindow"),
        @equal.gsym(thm("zbyte")),
        thm("zmeta"),
        thm("zbuffer_nil"),
        @lists.thm("LENGTH"),
        thm("star_assoc"),
      ],
    ),
    strip(),
    arw([]),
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
fn member_header() -> Fragment raise {
  let code = member_code()
  let (ops, _, _) = split_loop(
    @kernel.rand(@basics.dest_list(code).head().unwrap()),
  )
  let q = member_q()
  fragment(
    "zmember_header",
    zvars,
    q,
    member_pre(),
    ops,
    initial_blocks(),
    "[\{q},\{q}]",
    header_vcs(),
    rws=[@lists.thm("EL_CONS")],
  )
}

///|
fn trailer_vcs() -> Array[@tactics.Tactic] raise {
  let input = "(input : \{bs})"
  let scan = at("zsub_lt", ["LENGTH(\{input})", "(i : Num)", "4"])
  let bounds = seq([
    get_fact("zalign", ["(p : Num)", "(b : Num)", "(i : Num)"]),
    @tactics.pop_assum(t => both([t])),
    @tactics.mp_tac(scan),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_then(t => both([t]))]),
    ),
    val_words_tac(),
  ])
  let fail = seq([
    bounds,
    have("!((i : Num)+4 <= LENGTH(\{input}))", @int.asm_arith_tac),
    resolve_by("ztrailer", [thm("ztrailer")]),
    member_done(),
  ])
  let read = seq([bounds, @int.asm_arith_tac])
  let w = @words.thm
  let packed = [
    w("word_jshl"),
    w("word_zx"),
    @equal.gsym(w("WORD_ADD")),
    w("WORD_SHL_WORD"),
    w("VAL_WORD"),
    w("DIMINDEX_32"),
  ]
  let finish = seq([
    bounds,
    have("(i : Num)+4 <= LENGTH(\{input})", @int.asm_arith_tac),
    resolve_by("ztrailer", [thm("ztrailer")]),
    take_star(),
    arw(
      [
        "zmember_ret", "zexpected", "zcount", "zout", "zpos", "zkind", "zfits", "zdata",
        "zmeta", "zbuffer", "adler_trailer", "zbyte",
      ].map(thm) +
      [@lists.thm("LENGTH_REVERSE")] +
      packed,
    ),
    calc(),
    rw([thm("star_assoc"), thm("zroom_open")]),
    @tactics.disch_tac,
    exs([ws]),
    take_star(),
    arw(
      star_rules() +
      [
        @arith.thm("ADD_CLAUSES"),
        arith(
          "∀ a : Num, ∀ b : Num, ∀ c : Num, ∀ d : Num, d+(16777216*a+65536*b+256*c) == 16777216*a+65536*b+256*c+d",
        ),
      ],
    ),
  ])
  [fail, read, read, read, read, finish]
}

///|
fn member_trailer() -> Fragment raise {
  let fr = region("star((other_cell : \{hprop}),\{frame})")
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
  let focus = @equal.once_depth_conv(@logic.focus_region(1))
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
  let code = member_code()
  let (_, _, ops) = split_loop(
    @kernel.rand(@basics.dest_list(code).head().unwrap()),
  )
  let q = member_q()
  fragment(
    "zmember_trailer",
    zvars,
    q,
    trailer_start(),
    ops,
    q,
    "[\{q},\{q}]",
    trailer_vcs(),
    rules=["zload"] + @logic.step_rules,
  )
}

///|
fn term_pre(
  term : @kernel.Thm,
  p : @kernel.Term,
  tac : @tactics.Tactic,
) -> @kernel.Thm raise {
  let args = @basics.strip_comb(@kernel.concl(term)).1.to_array()
  let rule = @bool.ispecl(
    @list.List(args[:4].to_owned() + [p] + args[4:].to_owned()),
    thm("sl_term_pre"),
  )
  let hyp = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0).0
  @bool.mp(
    rule,
    @bool.conj(
      @tactics.prove(hyp, seq([tac, @logic.show_goal("term_pre")])),
      term,
    ),
  )
}

///|
fn member_block() -> Fragment raise {
  let inner = member_header().then_(member_loop()).then_(member_trailer())
  let f = functions()[role("member").ordinal]
  let q = tm(member_q())
  let nil = tm("(NIL : List[Value])")
  let ot = tm("SOME(T_num(T_i32))")
  let a = @basics.strip_comb(@kernel.concl(inner.safe)).1.to_array()
  let ls = tm("[\{member_q()}]")
  let block = @bool.ispecl(
    @list.List(a[:5].to_owned() + [ot, a[6], a[5], q, q, ls, nil]),
    thm("sl_block_g"),
  )
  let arity = @basics.dest_conj(@basics.dest_imp(@kernel.concl(block)).0).0
  let size = @tactics.prove(
    arity,
    seq([
      @logic.beta_goal(),
      strip(),
      arw([thm("tbv_results"), @lists.thm("LENGTH")]),
      @logic.show_goal("size"),
    ]),
  )
  let raw = @bool.mp(block, @bool.conj(size, inner.safe))
  let (p, code, post, _) = @logic.triple_l_terms(@kernel.concl(raw))
  let pre = tm(body_pre("(\{f.pre})", "(args : List[Value])", f.zeros()))
  let goal = @basics.list_mk_icomb(
    "sl_triple_g",
    @list.List(a[:5].to_owned() + [pre, code, q, ls]),
  )
  let ent = seq([
    rw([thm("st"), @lists.thm("APPEND")]),
    strip(),
    subst_vars(),
    arw([@lists.thm("APPEND")]),
    @int.asm_arith_tac,
  ])
  let safe = @tactics.prove(
    goal,
    seq([
      @tactics.match_mp_tac(thm("sl_conseq_g")),
      @tactics.exists_tac(p),
      @tactics.exists_tac(post),
      @tactics.exists_tac(ls),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(@list.List([@tactics.accept_tac(raw), ent])),
      @logic.show_goal("block"),
    ]),
  )
  let r = region("(h : \{heap}) => (\{limits}) && \{memory(original,frame)}(h)")
  let st = tm("st(NIL,\{initial_locals()},\{r})")
  let lift = @bool.ispecl(
    @list.List(a[:6].to_owned() + [st] + a[6:].to_owned()),
    thm("sl_pre_g"),
  )
  let imp = @basics.dest_conj(@basics.dest_imp(@kernel.concl(lift)).0).0
  let s = @bool.mp(
    lift,
    @bool.conj(
      @tactics.prove(imp, seq([ent, @logic.show_goal("imp")])),
      inner.safe,
    ),
  )
  let wrapped = @logic.block_term(
    ok_specs(),
    @logic.total_g(s, term_pre(inner.term, st, ent)),
    nil,
    ot,
  )
  { safe, term: term_pre(wrapped, pre, ent), }
}

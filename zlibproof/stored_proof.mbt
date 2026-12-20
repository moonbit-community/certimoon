// The outer rank counts bytes still available at a block boundary.
// During the copy the already validated command's prospective result
// is invariant: advancing by one byte unfolds stored_bytes once.

///|
fn history_mem() -> String {
  memory(["zbuffer(buf,hist)", "m0", "m1"], frame, open_work=true)
}

///|
fn member_state(fields : String, fact : String, regs : Array[String]) -> String {
  state_lambda +
  "vs == NIL && (∃ i : Num, ∃ hist : \{bs}, \{fields}\{limits} && !(val((nw : Word[32])) < 16) && \{fact} && lc == \{values(reg_vars+regs)} && \{history_mem()}(h))"
}

///|
fn blocks(rank : String) -> String {
  member_state(
    "∃ fuel : Num, ∃ hdr : Word[32], ",
    "i <= LENGTH(input) && LENGTH(hist) <= LENGTH(buf) && LENGTH(input)-i <= fuel && zscan(SUC(fuel),input,LENGTH(buf),i,hist) == \{res} && \{rank}",
    ["word(i)", zero, "word(LENGTH(hist))", "hdr"],
  )
}

///|
fn copying(rank : String) -> String {
  member_state(
    "∃ fuel : Num, ∃ hdr : Word[32], ∃ n : Num, ",
    "i+n <= LENGTH(input) && LENGTH(hist)+n <= LENGTH(buf) && LENGTH(input)-(i+n) < fuel && LENGTH(input)-(i+n) < (outer : Num) && zafter(input,LENGTH(buf),fuel,hdr,i+n,stored_bytes(n,input,i,hist)) == \{res} && \{rank}",
    ["word(i)", "word(n)", "word(LENGTH(hist))", "hdr"],
  )
}

///|
fn member_loop() -> Fragment raise {
  def(
    "zafter", "zafter(input,cap,fuel,(hdr : Word[32]),i,hist) == (if MOD(val(hdr),2) == 1 { ztrailer(input,i,hist) } else { zscan(fuel,input,cap,i,hist) })",
  )
  let code = @wasm.code_of_wat(zlib_func_2_wat)
  let (_, outer, _) = split_loop(
    @kernel.rand(@basics.dest_list(code).head().unwrap()),
  )
  let (check, inner, last) = split_loop(outer)
  let q = member_q()
  let vars = zvars + "∀ outer : Num, "
  let back = blocks("LENGTH(input)-i < outer")
  let ib = copying("n < r")
  let after = copying("n == 0")
  let body = fragment(
    "stored_copy_body",
    vars + "∀ r : Num, ",
    q,
    copying("n == r"),
    @basics.dest_list(inner).to_array(),
    after,
    "[\{ib},\{back},\{q},\{q}]",
    copy_vcs(),
    rules=["zstore"] + @logic.step_rules,
  )
  let start = copying("n < LENGTH(buf)+1")
  let copies = body.ranked(
    "stored_copy_loop",
    "r",
    "LENGTH((buf : \{bs}))",
    start,
    copy_rank(),
    copy_rank(),
  )
  let checked = fragment(
    "stored_check",
    vars,
    q,
    blocks("LENGTH(input)-i == outer"),
    check,
    start,
    "[\{back},\{q},\{q}]",
    block_vcs(),
  )
  let end = fragment(
    "stored_next",
    vars,
    q,
    after,
    last,
    trailer_start(),
    "[\{back},\{q},\{q}]",
    next_vcs(),
  )
  let first = blocks("LENGTH(input)-i < LENGTH(input)+1")
  let rank = seq([
    strip(),
    arw([]),
    exs(["LENGTH((input : \{bs}))-(i : Num)"]),
    @tactics.conj_tac,
    @tactics.first(
      @list.List([
        solve(@int.asm_arith_tac),
        seq([
          exs([
            "(i : Num)",
            "(hist : \{bs})",
            "(fuel : Num)",
            "(hdr : Word[32])",
          ]),
          arw([]),
        ]),
      ]),
    ),
  ])
  checked
  .then_(copies)
  .then_(end)
  .ranked(
    "stored_blocks",
    "outer",
    "LENGTH((input : \{bs}))",
    first,
    rank,
    rank,
  )
}

///|
fn member_q() -> String {
  state_lambda +
  "vs == \{values([member_result])} && (\{post_facts}) && \{memory(written,frame)}(h)"
}

///|
fn trailer_start() -> String {
  member_state(
    "∃ hdr : Word[32], ",
    "i <= LENGTH(input) && LENGTH(hist) <= LENGTH(buf) && ztrailer(input,i,hist) == \{res}",
    ["word(i)", zero, "word(LENGTH(hist))", "hdr"],
  )
}

///|
fn next_vcs() -> Array[@tactics.Tactic] raise {
  let facts = seq([
    both([
      @equal.gsym(@words.thm("VAL_EQ_0")),
      thm("zmask_1"),
      @arith.thm("ADD_CLAUSES"),
      thm("stored_bytes"),
    ]),
  ])
  let back = seq([
    facts,
    exs(["(i : Num)", "(hist : \{bs})", "(fuel : Num)-1"]),
    have("SUC((fuel : Num)-1) == fuel", @int.asm_arith_tac),
    have("!(MOD(val((hdr : Word[32])),2) == 1)", @int.asm_arith_tac),
    resolve_by("zafter", [thm("zafter")]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let done = seq([
    facts,
    exs(["(i : Num)", "(hist : \{bs})"]),
    both([thm("zlow")]),
    resolve_by("zafter", [thm("zafter")]),
    arw([]),
  ])
  [back, done]
}

///|
fn copy_vcs() -> Array[@tactics.Tactic] raise {
  let base = seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(ths([@equal.gsym(@words.thm("VAL_EQ_0"))])),
    ),
    val_words_tac(),
  ])
  let bounds = seq([
    base,
    have("LENGTH((hist : \{bs})) < LENGTH((buf : \{bs}))", @int.asm_arith_tac),
    have("LENGTH((hist : \{bs})) <= LENGTH((buf : \{bs}))", @int.asm_arith_tac),
  ])
  let dec = lemma(
    "zdec",
    "∀ n : Num, word_sub((word(SUC(n)) : Word[32]),word(1)) == word(n)",
    seq([
      gen(),
      rw([@arith.thm("ADD1"), @words.thm("WORD_ADD")]),
      g => @tactics.accept_tac(@words.word_rule(g.1))(g),
    ]),
  )
  let byte = "EL((i : Num),(input : \{bs}))"
  let next = seq([
    bounds,
    have(
      "∃ j : Num, (r : Num) == SUC(j)",
      seq([exs(["(r : Num)-1"]), @int.asm_arith_tac]),
    ),
    @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
    @logic.subst_only("r"),
    exs([
      "(i : Num)+1",
      "CONS(\{byte},(hist : \{bs}))",
      "(fuel : Num)",
      "(j : Num)",
    ]),
    both([
      thm("stored_bytes"),
      dec,
      @equal.gsym(@words.thm("WORD_ADD")),
      thm("byte_roundtrip"),
      @lists.thm("LENGTH"),
      arith("∀ i : Num, ∀ j : Num, i+1+j == i+SUC(j)"),
    ]),
    take_star(),
    asimp([thm("zbuffer_store")]),
    strip(),
    arw([]),
    rw([@arith.thm("ADD1")]),
    @int.asm_arith_tac,
  ])
  let done = seq([
    base,
    have("(r : Num) == 0", @int.asm_arith_tac),
    @logic.subst_only("r"),
    exs(["(i : Num)", "(hist : \{bs})", "(fuel : Num)"]),
    arw([]),
  ])
  [
    seq([base, @int.asm_arith_tac]),
    seq([bounds, asimp([thm("zbuffer_length")])]),
    next,
    done,
  ]
}

///|
fn copy_rank() -> @tactics.Tactic raise {
  seq([
    strip(),
    arw([]),
    exs(["(n : Num)"]),
    @tactics.conj_tac,
    @tactics.first(
      @list.List([
        solve(@int.asm_arith_tac),
        seq([
          exs([
            "(i : Num)",
            "(hist : \{bs})",
            "(fuel : Num)",
            "(hdr : Word[32])",
            "(n : Num)",
          ]),
          arw([]),
        ]),
      ]),
    ),
  ])
}

///|
fn check_facts(stage : Int32) -> @tactics.Tactic raise {
  let ts = [
    both([
      thm("val_ule"),
      thm("zhalf"),
      @equal.gsym(@words.thm("WORD_ADD")),
      @equal.gsym(@words.thm("VAL_EQ_0")),
      thm("zmask_3"),
      thm("zshr_1"),
      thm("val_byte_zx"),
      @equal.gsym(thm("zbyte")),
    ]),
    val_words_tac(),
    both([
      @equal.gsym(thm("ztype")),
      @equal.gsym(thm("zlen")),
      @equal.gsym(thm("zcompl")),
      thm("zlen_test"),
    ]),
  ]
  let vi = "(i : Num)"
  let input = "(input : \{bs})"
  let n = "LENGTH(\{input})"
  let cap = "LENGTH((buf : \{bs}))"
  let op = (x : String, y : String, z : String) => {
    let rule = at("zsub_lt", [x, y, z])
    seq([
      @tactics.mp_tac(rule),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_then(t => both([t]))]),
      ),
    ])
  }
  if stage >= 2 {
    ts.push(have("\{vi} < \{n}", @int.asm_arith_tac))
  }
  if stage >= 3 {
    ts.push(op(n, vi, "5"))
  }
  if stage >= 4 {
    ts.push(have("\{vi}+5 <= \{n}", @int.asm_arith_tac))
    ts.push(@tactics.strip_assume_tac(at("zlen_bounds", [input, vi])))
  }
  let len = "zlen(\{input},\{vi})"
  if stage >= 5 {
    ts.push(op(n, "\{vi}+5", len))
  }
  if stage >= 6 {
    ts.push(have("\{vi}+5+\{len} <= \{n}", @int.asm_arith_tac))
    ts.push(op(cap, "LENGTH((hist : \{bs}))", len))
  }
  let condition = match stage {
    1 => "!(\{vi} < \{n})"
    3 => "!(\{vi}+5 <= \{n})"
    5 => "!(\{vi}+5+\{len} <= \{n})"
    6 => "!(LENGTH((hist : \{bs}))+\{len} <= \{cap})"
    7 => "LENGTH((hist : \{bs}))+\{len} <= \{cap}"
    _ => ""
  }
  if condition != "" {
    ts.push(have(condition, @int.asm_arith_tac))
  }
  seq(ts)
}

///|
fn resolve_by(head : String, rules : Array[@kernel.Thm]) -> @tactics.Tactic {
  @tactics.first_x_assum(t => {
    let c = @kernel.concl(t)
    if !@basics.is_eq(c) || @logic.head_name(@equal.lhs(c)) != head {
      return @tactics.no_tac
    }
    seq([rw([@equal.gsym(t)]), arw(rules)])
  })
}

///|
fn member_done() -> @tactics.Tactic raise {
  seq([
    take_star(),
    arw(
      [
        "zmember_ret", "zexpected", "zcount", "zout", "zpos", "zkind", "zfits", "zdata",
        "zmeta", "zbuffer",
      ].map(thm) +
      [@lists.thm("LENGTH_REVERSE"), thm("star_assoc")],
    ),
    calc(),
    arw([]),
  ])
}

///|
fn block_vcs() -> Array[@tactics.Tactic] raise {
  let read = seq([check_facts(0), @int.asm_arith_tac])
  let read_offset = seq([check_facts(4), @int.asm_arith_tac])
  let fail = (k : Int32) => {
    seq([check_facts(k), resolve_by("zscan", [thm("zscan")]), member_done()])
  }
  let start = seq([
    check_facts(7),
    exs([
      "(i : Num)+5",
      "(hist : \{bs})",
      "(fuel : Num)",
      "zlen((input : \{bs}),(i : Num))",
    ]),
    rw([
      thm("zafter"),
      thm("val_byte_zx"),
      @equal.gsym(thm("zbyte")),
      @equal.gsym(thm("zfinal")),
    ]),
    resolve_by("zscan", [thm("zscan")]),
    arw([]),
    @int.asm_arith_tac,
  ])
  [
    fail(1),
    read,
    fail(2),
    fail(3),
    read_offset,
    read_offset,
    read_offset,
    read_offset,
    fail(4),
    fail(5),
    fail(6),
    start,
  ]
}

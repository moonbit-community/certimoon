///|
fn history_mem(cursor~ : Bool = false) -> String {
  memory(
    ["zbuffer(buf,hist)", "m0", "m1"],
    seed_frame,
    open_work=true,
    cursor=if cursor { Some("EL(1021,"+ws+")") } else { None },
    scratch="arr(val((work : Word[32]))+8,(ws : \{ws_ty}))",
  )
}

///|
pub fn member_q() -> String {
  state_lambda +
  "vs == \{values([member_result])} && (\{post_facts}) && \{raw_memory(res,fr=seed_frame)}(h)"
}

///|
fn resolve_by(head : String, rules : Array[@kernel.Thm]) -> @tactics.Tactic {
  @tactics.first_x_assum(t => {
    let c = @kernel.concl(t)
    if !@basics.is_eq(c) ||
      @logic.head_name(@equal.lhs(c)) != head ||
      @logic.head_name(@equal.rhs(c)) != "zraw" {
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
        "zmember_ret", "zraw_meta", "zout", "zpos", "zkind", "zraw_fits", "zdata",
        "zmeta", "zbuffer",
      ].map(thm) +
      [@lists.thm("LENGTH_REVERSE"), @arith.thm("LE_REFL"), thm("star_assoc")],
    ),
    calc(),
    arw([thm("star_assoc"),thm("zroom_open")]),
    @tactics.disch_tac,
    exs([ws]),
    arw([]),
  ])
}

///|
fn phase_cut() -> Fragment raise {
  let (ops, _, _) = split_loop(head_block())
  let go = (n : Int32) => {
    seq([
      comparisons(),
      if n == 0 {
        seq([
          have("(mode : Num) == 0", @int.asm_arith_tac),
          @logic.subst_only("mode"),
        ])
      } else {
        @tactics.undisch_then(tm("!((mode : Num) == 0)"), t => {
          seq([both([t]), @tactics.assume_tac(t)])
        })
      },
      both([arith("!(1 == 0)")]),
      witnesses({}),
      arw([]),
      calc(),
      arw([]),
      @int.asm_arith_tac,
    ])
  }
  let ls = if source_leaf() {
    plain_labels()
  } else {
    [tokens(), end_block()] + outer_labels()
  }
  cut(
    "zphase_switch",
    blocks("\{remaining} == outer"),
    ops,
    header_start(),
    ls,
    [go(1), go(0)],
  )
}

///|
fn header_start() -> String {
  registers(
    [],
    "b < 8 && \{remaining} <= fuel && \{remaining} == outer && \{head_scan} == \{res}",
    [(23, "0")],
  )
}

///|
fn member_loop() -> Fragment raise {
  // Header and Tokens are the two phases of a single ranked loop.
  // Both compressed block types share a token loop and the same history.
  let header = if source_leaf() {
    phase_cut()
    .then_(header_refill())
    .then_(block_tag())
    .then_(plain_choose())
    .then_(stored_checks())
    .then_(stored_copy())
    .block()
    .then_(dynamic_header())
    .block()
  } else {
    phase_cut()
    .then_(header_refill())
    .then_(block_tag())
    .then_(plain_arm())
    .then_(dynamic_header())
    .block()
  }
  let body = header.then_(compressed_tokens()).block().then_(block_end_cut())
  let rank = ranked_by("\{bit_end}-(p : Num)")
  body.ranked("zcommand_loop", "outer", bit_end, initial_blocks(), rank, rank)
}

///|
fn header_refill() -> Fragment raise {
  let (_, code, _) = split_loop(head_block())
  Field::BlockHeader.refill(code)
}

///|
fn stored_ops() -> Array[@kernel.Term] raise {
  if source_leaf() {
    return head_tail()[30:].to_owned()
  }
  @basics.dest_list(if_ops(head_tail()[head_if()])).to_array()
}

///|
/// A zero-length branch and seven stack operands precede memory.copy.
fn stored_parts() -> (Array[@kernel.Term], Array[@kernel.Term]) raise {
  let ops = stored_ops()
  for i, op in ops {
    if @logic.head_name(op) == "Memory_copy" {
      return (ops[12:i-10].to_owned(), ops[i-10:].to_owned())
    }
  }
  raise Failure("expected stored memory.copy")
}

///|
fn stored_at() -> String {
  registers(
    [],
    "b == 0 && \{remaining} < fuel && \{remaining} < outer && zstored(seed,win,input,LENGTH(buf),fuel,i,hist,last) == \{res}",
    [(23, "0")],
  )
}

///|
fn block_tag() -> Fragment raise {
  let tag = "le_bits(\{source},(p : Num)+1,2)"
  let bit = "stream_bit(\{source},(p : Num))"
  let args = [source, "(p : Num)", "(b : Num)"]
  let facts = seq([
    get_fact("zconsume_bit", args),
    get_fact("zconsume_tag", args),
    get_fact("zconsume", args + ["3"]),
    @tactics.assume_tac(at("stream_bit_bound", [source, "(p : Num)"])),
    @tactics.mp_tac(at("le_bits_bound", ["2", source, "(p : Num)+1"])),
    calc(),
    @tactics.disch_tac,
    use_words(),
    comparisons(),
    have("(p : Num)+3 <= \{bit_end}", @int.asm_arith_tac),
  ])
  let fail = seq([
    facts,
    have("\{tag} == 3", @int.asm_arith_tac),
    resolve_by("zscan", header_rules() + commit_rules()),
    calc(),
    rw(commit_rules()),
    member_done(),
  ])
  let choose = (n : Int32) => {
    let changes = {
      "p": "(p : Num)+3",
      "b": "(b : Num)-3",
      "last": bit,
      "mode": "\{n}",
    }
    seq([
      have("\{tag} == \{n}", @int.asm_arith_tac),
      arw([thm("wasm_bool_zero")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      calc(),
      rw([]),
      witnesses(changes),
      arw([]),
      calc(),
      arw([]),
      if n == 0 {
        seq([
          get_fact("zalign", ["(p : Num)+3", "(b : Num)-3", "(i : Num)"]),
          resolve_by("zscan", []),
          asimp([thm("zstored_scan")]),
        ])
      } else if n == 1 {
        seq([
          resolve_by("zscan", header_rules() + commit_rules()),
          calc(),
          arw(commit_rules()),
        ])
      } else {
        seq([resolve_by("zscan", []), asimp([thm("zbegin_scan")])])
      },
      @int.asm_arith_tac,
    ])
  }
  let route = seq([
    facts,
    have("\{tag} == 0 || \{tag} == 1 || \{tag} == 2", @int.asm_arith_tac),
    @tactics.thenl(
      @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
      @list.List([choose(0), choose(1), choose(2)]),
    ),
  ])
  if source_leaf() {
    let src_facts = seq([both([thm("wasm_bool_zero")]), facts])
    return cut(
      "zblock_tag",
      Field::BlockHeader.ready(),
      head_tail()[:30].to_owned(),
      plain_entry(),
      plain_labels(),
      [
        fail,
        seq([src_facts, choose(2)]),
        seq([
          src_facts,
          have("\{tag} == 0 || \{tag} == 1", @int.asm_arith_tac),
          @tactics.thenl(
            @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
            @list.List([choose(0), choose(1)]),
          ),
        ]),
      ],
    )
  }
  cut(
    "zblock_tag",
    Field::BlockHeader.ready(),
    head_tail()[:head_if()].to_owned(),
    guarded_pre(plain_entry(), dyn_entry()),
    dyn_labels(),
    [fail, route],
  )
}

///|
pub fn sub_test(x : String, y : String, z : String) -> @tactics.Tactic raise {
  seq([
    @tactics.mp_tac(at("zsub_lt", [x, y, z])),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_then(t => both([t]))]),
    ),
  ])
}

///|
fn stored_checks() -> Fragment raise {
  let (ops, _) = stored_parts()
  let i = "(i : Num)"
  let len = "zlen(\{source},\{i})"
  let size = "LENGTH(\{source})"
  let cap = "LENGTH(\{history})"
  let before = seq([sub_test(size, i, "4"), val_words_tac()])
  let read = seq([before, @int.asm_arith_tac])
  let packed = seq([
    before,
    have("\{i}+4 <= \{size}", @int.asm_arith_tac),
    @tactics.strip_assume_tac(at("zlen_bounds", [source, i])),
    both([
      if source_leaf() { thm("source_half_mul") } else { thm("zhalf") },
      @equal.gsym(@words.thm("WORD_ADD")),
      @equal.gsym(thm("zbyte")),
      @equal.gsym(thm("zlen")),
      @equal.gsym(thm("zcompl")),
      thm("zcompl_read"),
      thm("zlen_test"),
    ]),
  ])
  let fits = seq([packed, sub_test(size, "\{i}+4", len)])
  let space = seq([
    fits,
    have("\{i}+4+\{len} <= \{size}", @int.asm_arith_tac),
    sub_test(capacity, cap, len),
  ])
  let fail = (tac : @tactics.Tactic, test_ : String) => {
    seq([
      tac,
      have(test_, @int.asm_arith_tac),
      resolve_by("zstored", [thm("zstored")]),
      member_done(),
    ])
  }
  let start = seq([
    space,
    have("\{cap}+\{len} <= \{capacity}", @int.asm_arith_tac),
    witnesses({ "i": "\{i}+4", "p": "8*(\{i}+4)", "n": len }),
    resolve_by("zstored", [thm("zstored")]),
    arw([thm("le_bits")]),
    @int.asm_arith_tac,
  ])
  cut(
    "zstored_checks",
    stored_at(),
    ops,
    copy_state(false, "n < LENGTH(buf)+1"),
    plain_labels(),
    [
      fail(before, "!(\{i}+4 <= \{size})"),
      read,
      read,
      read,
      read,
      seq([packed, resolve_by("zstored", [thm("zstored")]), member_done()]),
      fail(fits, "!(\{i}+4+\{len} <= \{size})"),
      fail(space, "!(\{cap}+\{len} <= \{capacity})"),
      start,
    ],
  )
}

///|
fn block_end_cut() -> Fragment raise {
  let ops = @basics.dest_list(member_ops()).to_array()
  let more = seq([
    comparisons(),
    have("!((last : Num) == 1)", @int.asm_arith_tac),
    have("SUC((fuel : Num)-1) == fuel", @int.asm_arith_tac),
    witnesses({
      "mode": "0",
      "ll": "(NIL : \{ns})",
      "dl": "(NIL : \{ns})",
      "fuel": "(fuel : Num)-1",
    }),
    resolve_by("zafter", [thm("zafter"), thm("zbooks")]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let stop = seq([
    comparisons(),
    have("(last : Num) == 1", @int.asm_arith_tac),
    get_fact("zalign", ["(p : Num)", "(b : Num)", "(i : Num)"]),
    witnesses({}),
    resolve_by("zafter", [thm("zafter"), thm("zbooks")]),
    arw([]),
    take_star(),
    @tactics.conv_tac(@equal.land_conv(@equal.rator_conv(@logic.focus_region(4)))),
    @tactics.disch_then(t => {
      let rest = @basics.strip_comb(@kernel.concl(t)).1.to_array()[1]
      let rule = @bool.ispecl(@list.List([tm(as_word("work")),rest,tm("(h : \{heap})"),tm(ws)]),thm("zfront_get"))
      seq([@tactics.assume_tac(t), @tactics.mp_tac(rule), arw(star_rules())])
    }),
  ])
  cut(
    "zblock_end",
    end_block(),
    ops[1:].to_owned(),
    trailer_start(),
    outer_labels(),
    [more, stop],
  )
}

///|
/// Do not issue a zero-byte copy. Empty points-to regions are valid even
/// at addresses outside the memory, while Wasm still checks both pointers.
fn stored_copy() -> Fragment raise {
  let i = "(i : Num)"
  let n = "(n : Num)"
  let zero = seq([
    comparisons(),
    have("\{n} == 0", @int.asm_arith_tac),
    @logic.subst_only("n"),
    have("(p : Num) == 8*\{i}", @int.asm_arith_tac),
    @logic.subst_only("p"),
    witnesses({ "p": "8*\{i}", "b": "0" }),
    both([thm("stored_bytes"), @arith.thm("ADD_CLAUSES")]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let side = seq([
    comparisons(),
    asimp([thm("zbuffer_length")]),
    @int.asm_arith_tac,
  ])
  let commit = seq([
    comparisons(),
    witnesses({
      "hist": "stored_bytes(\{n},\{source},\{i},\{history})",
      "i": "\{i}+\{n}",
      "p": "8*(\{i}+\{n})",
      "b": "0",
    }),
    take_star(),
    val_words_tac(),
    asimp([
      thm("zstored_bulk"), thm("zstored_slice"), thm("le_bits"),
      @equal.gsym(@words.thm("WORD_ADD")),
    ]),
    strip(),
    arw([]),
    @int.asm_arith_tac,
  ])
  cut(
    "zstored_copy",
    copy_state(false, "n < LENGTH(buf)+1"),
    stored_parts().1,
    dyn_entry(),
    plain_labels(),
    [zero, side, commit],
    rules=["st_memory_copy_slice"],
  )
}

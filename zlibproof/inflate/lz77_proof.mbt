///|
fn copy_state(match_ : Bool, rank : String) -> String {
  let common = "LENGTH(hist)+n <= LENGTH(buf)"
  if match_ {
    token_registers(
      ["n", "offset"],
      "\{common} && 1 <= offset && offset <= LENGTH(hist) && \{remaining} < outer && \{remaining} < fuel && zscan(fuel,seed,win,input,LENGTH(buf),ZState(p,copy(n,offset,hist),\{token_phase})) == \{res} && \{rank}",
      [(15, "n"), (20, "offset")],
    )
  } else {
    let left = "8*LENGTH(input)-8*(i+n)"
    registers(
      ["n"],
      "\{common} && b == 0 && i+n <= LENGTH(input) && \{left} < outer && \{left} < fuel && zafter(seed,win,input,LENGTH(buf),fuel,8*(i+n),stored_bytes(n,input,i,hist),last) == \{res} && \{rank}",
      [(15, "n"), (23, "0")],
    )
  }
}

///|
/// The next match byte is the byte at out_pos-offset in the *current*
/// buffer. Reapply this lemma after each write, even when n > offset.
fn copy_rules() -> Unit raise {
  let _ = lemma(
    "zbuffer_read",
    "∀ buf : \{bs}, ∀ hist : \{bs}, ∀ d : Num, 1 <= d && d <= LENGTH(hist) → EL(LENGTH(hist)-d,zbuffer(buf,hist)) == EL(d-1,hist)",
    seq([
      strip(),
      have("LENGTH(\{history})-(d : Num) < LENGTH(hist)", @int.asm_arith_tac),
      @tactics.mp_tac(
        at("copy_forward_index", ["SUC(0)", "(d : Num)", history, "0"]),
      ),
      arw([
        arith("0 < SUC(0)"),
        thm("zbuffer"),
        thm("copy"),
        @lists.thm("REVERSE"),
        @lists.thm("EL_APPEND"),
        @lists.thm("LENGTH_REVERSE"),
        @arith.thm("ADD_CLAUSES"),
        @arith.thm("LT_REFL"),
        @arith.thm("SUB_REFL"),
        @lists.thm("EL"),
        @lists.thm("HD"),
      ]),
      @meson.meson_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "zdec",
    "∀ n : Num, word_sub((word(SUC(n)) : Word[32]),word(1)) == word(n)",
    seq([
      gen(),
      rw([@arith.thm("ADD1"), @words.thm("WORD_ADD")]),
      g => @tactics.accept_tac(@words.word_rule(g.1))(g),
    ]),
  )
  let fr = region("star(pts(val((src : Word[32])),\{source}),\{frame})")
  let load = @equal.beta_rule(
    at("st_load_byte_offset", [
      "(v : List[Value])",
      "(l : List[Value])",
      "(dst : Word[32])",
      "(xs : \{bs})",
      fr,
      "(j : Word[32])",
      "0",
      "0",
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
    "zhistory_load",
    @bool.gen_all(
      @simp.rewrite_rule(ths([@arith.thm("ADD_CLAUSES"), @class.thm("ETA_AX")]))(
        load,
      ),
    ),
  )
}

///|
fn short_vcs() -> Array[@tactics.Tactic] raise {
  let base = seq([
    comparisons(),
    asimp([thm("zword_sub")]),
    val_words_tac(),
    asimp([thm("zbuffer_read")]),
  ])
  let bounds = seq([
    base,
    have("LENGTH(\{history}) < \{capacity}", @int.asm_arith_tac),
    have("LENGTH(\{history}) <= \{capacity}", @int.asm_arith_tac),
  ])
  let byte = "EL((offset : Num)-1,\{history})"
  let changes = { "hist": "CONS(\{byte},\{history})", "n": "(j : Num)" }
  let next = seq([
    bounds,
    have(
      "∃ j : Num, (r : Num) == SUC(j)",
      seq([exs(["(r : Num)-1"]), @int.asm_arith_tac]),
    ),
    @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
    @logic.subst_only("r"),
    witnesses(changes),
    both([
      thm("copy"),
      thm("zdec"),
      @equal.gsym(@words.thm("WORD_ADD")),
      thm("byte_roundtrip"),
      @lists.thm("LENGTH"),
    ]),
    take_star(),
    asimp([thm("zword_sub")]),
    val_words_tac(),
    asimp([thm("zbuffer_read"), thm("zbuffer_store")]),
    strip(),
    arw([]),
    rw([@arith.thm("ADD1")]),
    @int.asm_arith_tac,
  ])
  let done = seq([
    base,
    have("(r : Num) == 0", @int.asm_arith_tac),
    @logic.subst_only("r"),
    witnesses({}),
    arw([]),
  ])
  [
    seq([base, asimp([thm("zbuffer_length")]), @int.asm_arith_tac]),
    seq([bounds, asimp([thm("zbuffer_length")])]),
    next,
    done,
  ]
}

///|
fn match_copy() -> Fragment raise {
  let labels = [end_block()] + outer_labels()
  let (ops, body, tail) = token_parts(4)
  let pre = copy_state(true, "n <= 258")
  let small = copy_state(true, "n < 16")
  let large = copy_state(true, "16 <= n && n <= 258")
  let gate = cut(
    "zmatch_size",
    pre,
    ops[ops.length() - 4:ops.length() - 1].to_owned(),
    guarded_pre(large, small),
    labels,
    [
      seq([
        rw([thm("wasm_bool_zero"), thm("val_uge")]),
        val_words_tac(),
        @class.cond_cases_tac,
        witnesses({}),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let bulk = long_match(
    split_loop(if_ops(ops.last().unwrap())),
    large,
    small,
    [small] + labels,
  ).guarded()
  let rank = ranked_by("(n : Num)")
  let done = copy_state(true, "n == 0")
  let short = cut(
    "zmatch_byte_step",
    copy_state(true, "n == r"),
    @basics.dest_list(body).to_array(),
    done,
    [copy_state(true, "n < r")] + labels,
    short_vcs(),
    inner=true,
    rules=["zhistory_load", "zstore"],
  ).ranked("zmatch_byte", "r", "15", small, rank, rank)
  let more = seq([
    have("SUC((fuel : Num)-1) == fuel", @int.asm_arith_tac),
    witnesses({ "fuel": "(fuel : Num)-1" }),
    both([thm("copy")]),
    arw([]),
    @int.asm_arith_tac,
  ])
  gate
  .then_(bulk)
  .then_(short)
  .then_(cut("zmatch_commit", done, tail, end_block(), labels, [more]))
}

///|
/// Each copy reads only committed data. The loop appends one full
/// period, doubling its length while decreasing the remaining count.
/// The last copy can therefore handle any positive remainder in one go.
fn long_match(
  parts : (Array[@kernel.Term], @kernel.Term, Array[@kernel.Term]),
  large : String,
  post : String,
  labels : Array[String],
) -> Fragment raise {
  let (prefix, body, tail) = parts
  let d = "(offset : Num)"
  let n = "(n : Num)"
  let r = "(r : Num)"
  let dest = "(buf : \{bs})"
  let side = seq([
    comparisons(),
    asimp([thm("zword_sub"), thm("zbuffer_length")]),
    val_words_tac(),
    @int.asm_arith_tac,
  ])
  let commit = (rle : Bool) => {
    let offset = if rle { "1" } else { d }
    seq([
      comparisons(),
      have("SUC((fuel : Num)-1) == fuel", @int.asm_arith_tac),
      if rle {
        seq([
          have("\{d} == 1", @int.asm_arith_tac),
          @logic.subst_only("offset"),
          get_fact("zbuffer_read", [dest, history, "1"]),
          get_fact("zrle_bulk", [dest, history, n]),
        ])
      } else {
        get_fact("zmatch_bulk", [dest, history, n, d])
      },
      witnesses({
        "hist": "copy(\{n},\{offset},\{history})",
        "fuel": "(fuel : Num)-1",
      }),
      take_star(),
      asimp([thm("zword_sub"), thm("byte_roundtrip")]),
      val_words_tac(),
      arw([
        @arith.thm("SUB_REFL"),
        thm("copy_length"),
        @equal.gsym(@words.thm("WORD_ADD")),
      ]),
      strip(),
      arw([]),
      @int.asm_arith_tac,
    ])
  }
  let positive = copy_state(true, "0 < n && n <= 258")
  let fill = cut(
    "zmatch_fill",
    large,
    prefix,
    positive,
    labels,
    [
      side,
      side,
      commit(true),
      seq([witnesses({}), arw([]), @int.asm_arith_tac]),
    ],
    rules=["zhistory_load", "zfill"],
  )
  let step = seq([
    comparisons(),
    have(
      "\{d} <= \{r} && LENGTH(\{history})+\{d} <= \{capacity}",
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    get_fact("zmatch_bulk", [dest, history, d, d]),
    get_fact("zcopy_double", [r, d, history]),
    witnesses({
      "hist": "copy(\{d},\{d},\{history})",
      "n": "\{r}-\{d}",
      "offset": "\{d}+\{d}",
    }),
    take_star(),
    asimp([thm("zword_sub")]),
    val_words_tac(),
    arw([thm("copy_length"), @equal.gsym(@words.thm("WORD_ADD"))]),
    strip(),
    arw([]),
    @int.asm_arith_tac,
  ])
  let stop = seq([
    comparisons(),
    witnesses({ "n": r }),
    arw([]),
    @int.asm_arith_tac,
  ])
  let rank = ranked_by(n)
  let last_copy = copy_state(true, "0 < n && n <= offset")
  let double = cut(
    "zmatch_double_step",
    copy_state(true, "0 < n && n == r"),
    @basics.dest_list(body).to_array(),
    last_copy,
    [copy_state(true, "0 < n && n < r")] + labels,
    [side, step, stop],
    inner=true,
    rules=["zwithin"],
  ).ranked("zmatch_double", "r", "258", positive, rank, rank)
  fill
  .then_(double)
  .then_(
    cut("zmatch_final", last_copy, tail, post, labels, [side, commit(false)], rules=[
      "zwithin",
    ]),
  )
}

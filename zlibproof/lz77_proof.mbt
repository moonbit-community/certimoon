///|
fn copy_state(match_ : Bool, rank : String) -> String {
  let common = "LENGTH(hist)+n <= LENGTH(buf)"
  if match_ {
    token_registers(
      ["n", "offset"],
      "\{common} && 1 <= offset && offset <= LENGTH(hist) && \{remaining} < outer && \{remaining} < fuel && zscan(fuel,input,LENGTH(buf),ZState(p,copy(n,offset,hist),\{token_phase})) == \{res} && \{rank}",
      [(15, "n"), (20, "offset")],
    )
  } else {
    let left = "8*LENGTH(input)-8*(i+n)"
    registers(
      ["n"],
      "\{common} && b == 0 && i+n <= LENGTH(input) && \{left} < outer && \{left} < fuel && zafter(input,LENGTH(buf),fuel,8*(i+n),stored_bytes(n,input,i,hist),last) == \{res} && \{rank}",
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
fn copy_vcs(match_ : Bool) -> Array[@tactics.Tactic] raise {
  let base = seq([
    comparisons(),
    if match_ {
      seq([
        asimp([thm("zword_sub")]),
        val_words_tac(),
        asimp([thm("zbuffer_read")]),
      ])
    } else {
      @tactics.all_tac
    },
  ])
  let bounds = seq([
    base,
    have("LENGTH(\{history}) < \{capacity}", @int.asm_arith_tac),
    have("LENGTH(\{history}) <= \{capacity}", @int.asm_arith_tac),
  ])
  let byte = if match_ {
    "EL((offset : Num)-1,\{history})"
  } else {
    "EL((i : Num),\{source})"
  }
  let changes = { "hist": "CONS(\{byte},\{history})", "n": "(j : Num)" }
  if !match_ {
    changes["i"] = "(i : Num)+1"
    changes["p"] = "8*((i : Num)+1)"
  }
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
      thm("stored_bytes"),
      thm("copy"),
      thm("le_bits"),
      thm("zdec"),
      @equal.gsym(@words.thm("WORD_ADD")),
      thm("byte_roundtrip"),
      @lists.thm("LENGTH"),
      arith("∀ i : Num, ∀ j : Num, i+1+j == i+SUC(j)"),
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
fn copy_loop(match_ : Bool) -> Fragment raise {
  let name = if match_ { "zmatch" } else { "zstored" }
  let labels = (if match_ { [] } else { [dyn_entry(), tokens()] }) +
    [end_block()] +
    outer_labels()
  let (_, wide, rest) = if match_ { token_parts(4) } else { header_parts() }
  let first = wide_loop(match_, false, wide, labels)
  let (_, body, tail) = loop_parts(rest)
  let (words, body, tail) = if match_ {
    let (_, bytes, tail) = loop_parts(tail)
    (first.then_(wide_loop(true, true, body, labels)), bytes, tail)
  } else {
    (first, body, tail)
  }
  let rank = ranked_by("(n : Num)")
  let done = copy_state(match_, "n == 0")
  let loop_ = cut(
    name + "_copy_step",
    copy_state(match_, "n == r"),
    @basics.dest_list(body).to_array(),
    done,
    [copy_state(match_, "n < r")] + labels,
    copy_vcs(match_),
    inner=true,
    rules=(if match_ { ["zhistory_load"] } else { [] }) + ["zstore"],
  ).ranked(
    name + "_copy",
    "r",
    capacity,
    copy_state(match_, "n < LENGTH(buf)+1"),
    rank,
    rank,
  )
  let more = if match_ {
    seq([
      have("SUC((fuel : Num)-1) == fuel", @int.asm_arith_tac),
      witnesses({ "fuel": "(fuel : Num)-1" }),
      both([thm("copy")]),
      arw([]),
      @int.asm_arith_tac,
    ])
  } else {
    seq([
      have("(p : Num) == 8*(i : Num)", @int.asm_arith_tac),
      @logic.subst_only("p"),
      witnesses({ "p": "8*(i : Num)", "b": "0" }),
      both([thm("stored_bytes"), @arith.thm("ADD_CLAUSES")]),
      arw([]),
      @int.asm_arith_tac,
    ])
  }
  words
  .then_(loop_)
  .then_(
    cut(
      name + "_commit",
      done,
      tail,
      if match_ {
        end_block()
      } else {
        dyn_entry()
      },
      labels,
      [more],
    ),
  )
}

// The last pass walks the widths backwards, so each cursor is exactly
// one beyond the destination of the next nonzero symbol at that depth.

///|
fn sd_sort_inv(check : String, done_~ : Bool = false) -> String {
  let i = if done_ { word("word(0)") } else { "i" }
  let live = if done_ { "true" } else { "0 < val(i) && val(i) <= val(n)" }
  let vars = ["d", "b"] + (if done_ { [] } else { ["i"] }) + ["slot_"]
  sd_bstate(
    vars,
    ["d", "b", i, "word(\{sd_total_codes})", "word(\{sd_occupied})", "slot_"],
    "\{check} && \{live} && \{sd_want} && sd_scatter(rows,lens,val(lim),val(\{i}))",
  )
}

///|
fn sd_build_decide(f : Contract) -> Piece raise {
  let body = tm(f.goal())
  let step = ops(f)
  let partial = "!((word(\{sd_occupied}) : Word[32]) == word_jshl(word(1),lim)) && " +
    "word_and(allow,wasm_bool((word(\{sd_total_codes}) : Word[32]) == word(0))) == word(0)"
  scalar_piece(
    "build_decide",
    body,
    tm(sd_marked("true")),
    step[23:29].to_owned(),
    tm(sd_sort_inv("val(i) < val(n)+1")),
    vcs=sd_decide_vcs(),
    extra_rules=["sd_table_count_one"],
    afters=[sd_marked(partial)],
  )
}

///|
fn sd_build_sort(f : Contract) -> Piece raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let code = ops(f)
  let loop_ = code[29]
  assert_eq(@logic.head_name(loop_), "Loop")
  let start = sd_sort_inv("val(i) < val(n)+1")
  let back = sd_sort_inv("val(i) < (rank : Num)")
  let here = sd_sort_inv("val(i) == (rank : Num)")
  let leave = sd_sort_inv("true", done_=true)
  let after = sd_bstate(
    ["d", "b", "i", "slot_"],
    ["d", "b", "i", "word(\{sd_total_codes})", "word(\{sd_occupied})", "slot_"],
    "val(i)+1 == (rank : Num) && val(i) < val(n) && \{sd_want} && sd_scatter(rows,lens,val(lim),val(i))",
  )
  let swap = @words.word_rule(
    tm("word_add((p : Word[32]),(j : Word[32])) == word_add(j,p)"),
  )
  @logic.record(
    "sd_build_load",
    @equal.conv_rule(
      @equal.once_depth_conv(@simp.rewr_conv(swap)),
      thm("sd_symbol_load"),
    ),
  )
  let run = scalar_piece(
    "build_scatter",
    sd_iteration_goal(body, back),
    tm(here),
    @basics.dest_list(@kernel.rand(loop_)).to_array(),
    tm(leave),
    vcs=sd_sort_vcs(),
    afters=[after],
    extra_rules=[
      "sd_build_load", "sd_table_load32", "sd_table_store32", "sd_table_store16",
    ],
  )
  let rank = seq([
    strip,
    arw([]),
    sd_witness(["val(\{word("i")})"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          sd_witness([sd_rows, word("d"), word("b"), word("i"), word("slot_")]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  ])
  let done_ = scalar_piece(
    "build_result",
    body,
    tm(leave),
    code[30:].to_owned(),
    a[7],
    vcs=[
      seq([
        rw([@wasm.thm("wasm_bool")]),
        sd_witness([sd_rows]),
        arw([]),
        @tactics.match_mp_tac(thm("sd_scatter_end")),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([@words.thm("VAL_WORD_0")])),
        ),
        @tactics.first_assum(t => @tactics.accept_tac(t)),
      ]),
    ],
  )
  run
  .ranked(
    "sd_build_scatter_loop",
    "rank",
    "val(\{word("n")})",
    start,
    rank,
    rank,
  )
  .then_(done_)
}

///|
fn sd_decide_vcs() -> Array[@tactics.Tactic] raise {
  let xs = sd_lens
  let lim = word("lim")
  let allow = word("allow")
  let depth = "val(\{lim})"
  let t = "(rows' : \{bs})"
  let full = sd_fact("sd_build_full", [xs, lim], arw([]))
  let empty = sd_fact("sd_build_empty", [xs, lim, allow], arw([]))
  let single = sd_fact("sd_one_code", [t, xs, lim], arw([]))
  let accept = sd_fact(
    "sd_accept_decision",
    [xs, depth, allow],
    seq([arw([]), @int.asm_arith_tac]),
  )
  let decide = (some_ : Bool) => {
    seq([
      @logic.have(
        if some_ {
          sd_want
        } else {
          "!(\{sd_want})"
        },
        @meson.asm_meson_tac(ths([])),
      ),
      @tactics.first_x_assum(t => {
        if @basics.is_eq(@kernel.concl(t)) &&
          @logic.head_name(@equal.lhs(@kernel.concl(t))) == "sd_accept" {
          @tactics.all_tac
        } else {
          @tactics.no_tac
        }
      }),
    ])
  }
  let ret = (r : String) => {
    seq([
      @tactics.exists_tac(tm("(NIL : List[Value])")),
      arw([@lists.thm("APPEND"), @wasm.thm("wasm_bool")]),
      sd_witness([r]),
      arw([]),
    ])
  }
  let ok = (rows : String) => {
    seq([
      sd_witness([rows]),
      arw([@arith.thm("LE_REFL"), arith("∀ n : Num, n < n+1")]),
    ])
  }
  [
    seq([
      empty,
      accept,
      decide(true),
      sd_fact(
        "sd_rank_start_full",
        [xs, depth],
        seq([arw([]), @int.asm_arith_tac]),
      ),
      @logic.have(
        "ALL((x : Num) => x == 0,\{xs})",
        @meson.asm_meson_tac(ths([])),
      ),
      ret(sd_rows),
      @tactics.match_mp_tac(thm("sd_scatter_empty")),
      arw([]),
    ]),
    seq([sd_witness([sd_rows]), arw([])]),
    @int.asm_arith_tac,
    seq([full, empty, single, accept, decide(false), ret(t)]),
    seq([single, accept, decide(true), ok(t)]),
    seq([full, accept, decide(true), ok(sd_rows)]),
  ]
}

///|
fn sd_sort_vcs() -> Array[@tactics.Tactic] raise {
  let rows = sd_rows
  let xs = sd_lens
  let lim = word("lim")
  let i = word("i")
  let x = "word_sub(\{i},word(1))"
  let w = "(word_zx(EL(val(\{x}),\{sd_raw})) : Word[32])"
  let off = "val(word_jshl(\{w},word(2)))+128"
  let slot = "(word_sub(word(sd_at(\{rows},\{off})),word(1)) : Word[32])"
  let dest = "val(word_jshl(\{slot},word(1)))+192"
  let left = "sd_write(\{rows},\{off},\{slot})"
  let placed = "sd_write16(\{left},\{dest},\{x})"
  let sub = sd_fact("sd_emit_decrement", [i], arw([]))
  let read = seq([
    sub,
    sd_fact(
      "sd_build_width",
      [sd_raw, xs, lim, x],
      seq([arw([]), @int.asm_arith_tac]),
    ),
    sd_fact("sd_row_stride_2", [w], @int.asm_arith_tac),
    @logic.have("val(\{x})+1 == val(\{i})", @int.asm_arith_tac),
    @logic.have(
      "sd_scatter(\{rows},\{xs},val(\{lim}),val(\{x})+1)",
      seq([
        @tactics.pop_assum(t => rw([t])),
        @tactics.first_assum(t => @tactics.accept_tac(t)),
      ]),
    ),
  ])
  let bound = seq([read, @int.asm_arith_tac])
  let insert = seq([
    read,
    @logic.have(
      "1 <= val(\{w})",
      seq([
        @tactics.undisch_tac(tm("!(\{w} == word(0))")),
        rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
        @int.arith_tac,
      ]),
    ),
    sd_fact(
      "sd_scatter_store",
      [rows, xs, "val(\{lim})", x, w],
      seq([
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @tactics.first_assum(t => @tactics.accept_tac(t)),
            @int.asm_arith_tac,
          ]),
        ),
      ]),
    ),
  ])
  let room = seq([
    insert,
    sd_fact("sd_write_view", [rows, off, slot], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let put = seq([
    sd_witness([placed]),
    insert,
    sd_both([@equal.gsym(thm("sd_write16"))]),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(
      @list.List([
        @tactics.first_assum(t => @tactics.accept_tac(t)),
        @int.asm_arith_tac,
      ]),
    ),
  ])
  let skip = seq([
    sd_witness([rows]),
    read,
    @logic.have(
      "EL(val(\{x}),\{xs}) == 0",
      seq([
        @tactics.undisch_tac(tm("\{w} == word(0)")),
        rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
        @int.asm_arith_tac,
      ]),
    ),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(
      @list.List([
        @tactics.first_assum(t => @tactics.accept_tac(t)),
        @logic.solve(@int.asm_arith_tac),
        seq([
          @tactics.match_mp_tac(thm("sd_scatter_skip")),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(
            @list.List([
              @tactics.first_assum(t => @tactics.accept_tac(t)),
              @int.asm_arith_tac,
            ]),
          ),
        ]),
      ]),
    ),
  ])
  let retry = seq([
    sd_witness(["(rows' : \{bs})"]),
    @tactics.undisch_tac(tm("!(\{word("i'")} == word(0))")),
    arw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
    @int.asm_arith_tac,
  ])
  let stop = seq([
    sd_witness(["(rows' : \{bs})"]),
    @logic.subst_only("i'"),
    arw([]),
  ])
  [seq([sub, @int.asm_arith_tac]), bound, bound, room, put, skip, retry, stop]
}

// Lift each proved native control path through the public forwarding call (14 -> 16).
// Only state, its length, and the src/dst/table length words are needed by
// the checks. All remaining regions stay in the separation-logic frame.

///|
fn sd_control_data(next : String) -> Array[String] {
  let regions = []
  for (p, buf) in sd_borrowed {
    let x = "(\{buf} : \{bs})"
    let data = if p == "p" { next } else { x }
    regions.push("pts(val(\{word(p)}),\{data})")
    regions.push(sd_length_cell(p, "word(LENGTH(\{x}))"))
  }
  regions
}

///|
let sd_state = "(state : \{bs})"

///|
let sd_in_size = "word(LENGTH((input : \{bs})))"

///|
let sd_out_size = "word(LENGTH((dst0 : \{bs})))"

///|
let sd_crc_size = "word(LENGTH((crc : \{bs})))"

///|
fn sd_at_call(t : @kernel.Term) -> @kernel.Term raise {
  @kernel.vsubst(
    @list.List([
      (tm(sd_state), tm(sd_xs)),
      (tm(word(sd_in_size)), tm(word("sl"))),
      (tm(word(sd_out_size)), tm(word("dl"))),
      (tm(word(sd_crc_size)), tm(word("cl"))),
    ]),
    t,
  )
}

///|
fn sd_control_whole(c : Control) -> Unit raise {
  let contract = c.contract()
  let regs = sd_regs.map(word)
  let env = ["(fs : List[Cl])", "s_tabs((s : Wstore))", inst]
  let g = "sd_spec(\{inst})"
  let pred = "(result : \{sd_rel})"
  let cells = sd_control_data(sd_state)
  let input = sd_cells(cells)
  let next = if c == Done || c == Failed {
    sd_cleared(sd_state)
  } else {
    sd_state
  }
  let output = sd_cells(sd_control_data(next))
  let rest = [2, 4, 6, 7, 8].map(i => cells[i])
  let frame = region(rest).replace_all(
    old="(fp : \{rty})",
    new="(" + sd_heap_frame + ")",
  )
  let params = sd_regs.map(word) +
    [
      word(sd_in_size),
      word(sd_out_size),
      word(sd_crc_size),
      sd_state,
      frame,
      "(args : List[Value])",
    ]
  let table = @kernel.assume_rule(tm(native_fact))
  let specs = @bool.mp(at("sd_module_specs", env), table)
  let native = at("sd_" + contract.name + "_body_total", env + params)
  let total = @bool.mp(@bool.mp(native, specs), table)
  let body = @bool.gen(tm("(args : List[Value])"), total)
  let cost = @kernel.rand(@kernel.concl(total))
  let subst = (s : String) => {
    let actual = sd_at_call(tm(s))
    @kernel.vsubst(@list.List([(tm(frame), tm("(fp : \{rty})"))]), actual)
  }
  let pre_mem = sd_keep_frame(c.req(), sd_checked_cells(sd_xs))
  let forward = normal(
    @bool.ispecl(
      @list.List(
        ([g] + env + regs).map(tm) +
        [subst(pre_mem), subst(contract.post), cost],
      ),
      thm("sd_step_forward_total"),
    ),
  )
  let need = sd_fields(
    @kernel.assume_rule(@basics.dest_imp(@kernel.concl(forward)).0),
  )
  let arity = @tactics.prove(@kernel.concl(need[2]), arity_tac())
  let load = sd_accept(forward, [specs, table, arity, normal(body)])
  let call = sd_spec_at(load, [
    @logic.sa_false,
    "(NIL : List[\{@logic.sassn}])",
    "(vs0 : List[Value])",
    "f_locs((f : Wframe))",
  ])
  let (safe, term) = @bool.conj_pair(
    @simp.pure_rewrite_rule(ths([thm("sl_total_g")]))(call),
  )
  let fields = parts(@kernel.concl(safe))
  let budget = @term_syntax.print_term(@kernel.rand(@kernel.concl(term)))
  let args = values(sd_regs)
  let rule = at("sd_call_adequacy", [
    "14",
    env[0],
    inst,
    "(s : Wstore)",
    "(f : Wframe)",
    "(j : Num)",
    "(outside : \{heap})",
    "(vs0 : List[Value])",
    args,
    input,
    pred,
    budget,
  ])
  let unfold = [
    thm("sd_image_cells"),
    thm("region_cons"),
    thm("star_pure_r"),
    @equal.gsym(thm("star_assoc")),
    @class.thm("ETA_AX"),
    @pair.thm("FST"),
    @pair.thm("SND"),
  ]
  let stars = sd_stars() +
    [thm("region_cons"), @pair.thm("FST"), @pair.thm("SND")]
  let ans_at_call = @term_syntax.print_term(sd_at_call(tm(c.answer())))
  let pre = seq([
    rw([thm("sd_before")] + unfold),
    rw(stars),
    strip,
    @tactics.exists_tac(tm(args)),
    arw(stars),
  ])
  let post = seq([
    rw([thm("sd_after")] + unfold),
    rw(stars),
    strip,
    arw(stars),
    sd_witness([word(ans_at_call), output]),
    arw(stars),
  ])
  let safety = seq([
    @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
    @tactics.exists_tac(tm(g)),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @tactics.accept_tac(specs),
        seq([
          @tactics.match_mp_tac(thm("sl_conseq_g")),
          @tactics.exists_tac(fields[5]),
          @tactics.exists_tac(fields[7]),
          @tactics.exists_tac(fields[8]),
          @tactics.thenl(
            @tactics.repeat_tac(@tactics.conj_tac),
            @list.List([
              pre,
              @tactics.accept_tac(safe),
              post,
              @tactics.refl_tac,
              seq([rw([@lists.thm("LENGTH")]), strip, @int.asm_arith_tac]),
            ]),
          ),
        ]),
      ]),
    ),
  ])
  let termination = seq([
    @tactics.match_mp_tac(thm("sl_term_pre")),
    @tactics.exists_tac(fields[5]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([pre, @tactics.accept_tac(term)]),
    ),
  ])
  let req = @term_syntax.print_term(sd_at_call(tm(c.req())))
  let goal = sd_env +
    sd_registers +
    sd_buf_vars +
    "∀ result : \{sd_rel}, " +
    "\{sd_established} && region_image(\{input},outside,\{sd_memory}) && (\{req}) && result(\{ans_at_call},\{output}) → " +
    "(∃ budget : Num, sd_execution(14,fs,inst,s,f,j,outside,vs0,\{args},result,budget))"
  let _ = lemma(
    "sd_" + contract.name + "_total",
    goal,
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.exists_tac(@kernel.rand(@kernel.concl(term))),
      @tactics.conv_tac(@simp.rewr_conv(thm("sd_execution"))),
      @tactics.match_mp_tac(rule),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          safety,
          @tactics.thenl(@tactics.conj_tac, @list.List([termination, arw([])])),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
fn sd_prove_controls(ctx : Calls) -> (Piece, Piece, Piece) raise {
  let pre_valid = sd_pre_valid(ctx)
  let pre_crc = sd_pre_crc(ctx, pre_valid)
  let screen = sd_screen(ctx, pre_crc)
  for c in sd_stops {
    let _ = sd_control_body(ctx, c.contract(), c, pre_valid, pre_crc, screen)
    sd_control_whole(c)
  }
  (pre_valid, pre_crc, screen)
}

///|
fn sd_control_rules() -> Unit raise {
  let input = "(input : \{bs})"
  let dst = "(dst0 : \{bs})"
  let crc = "(crc : \{bs})"
  let slices = "val(\{word("i")})+val(\{word("n")}) <= LENGTH(\{input}) && val(\{word("off")})+val(\{word("cap")}) <= LENGTH(\{dst}) && val(\{word("eof")}) <= 1"
  let args = ["i", "n", "off", "cap", "eof"]
  let words = args.map(x => "∀ \{x} : Word[32], ").join("")
  let sl_res = @term_syntax.print_term(
    sd_at_call(tm("\{sd_slice_result(1)} == word(0)")),
  )
  let _ = lemma(
    "sd_slices_at_call",
    "∀ input : \{bs}, ∀ dst0 : \{bs}, " +
    words +
    "LENGTH(input) < 2147483648 && LENGTH(dst0) < 2147483648 → ((\{sl_res}) == (\{slices}))",
    seq([
      strip,
      @logic.have(
        "val(\{word(sd_in_size)}) == LENGTH(\{input})",
        seq([@tactics.match_mp_tac(thm("sd_val_word")), @int.asm_arith_tac]),
      ),
      @logic.have(
        "val(\{word(sd_out_size)}) == LENGTH(\{dst})",
        seq([@tactics.match_mp_tac(thm("sd_val_word")), @int.asm_arith_tac]),
      ),
      @tactics.mp_tac(
        at(
          "sd_slices_correct",
          [word(sd_in_size), word(sd_out_size)] + args.map(word),
        ),
      ),
      arw([]),
    ]),
  )
  let crc_res = @term_syntax.print_term(
    sd_at_call(tm("\{sd_crc_test} == word(0)")),
  )
  let _ = lemma(
    "sd_crc_at_call",
    "∀ state : \{bs}, ∀ crc : \{bs}, LENGTH(crc) < 2147483648 → " +
    "((\{crc_res}) == !(sd_at(state,24) == 2 && LENGTH(crc) < 8192))",
    seq([
      strip,
      @logic.have(
        "val(\{word(sd_crc_size)}) == LENGTH(\{crc})",
        seq([@tactics.match_mp_tac(thm("sd_val_word")), @int.asm_arith_tac]),
      ),
      @tactics.mp_tac(at("sd_crc_test_correct", [sd_state, word(sd_crc_size)])),
      arw([]),
    ]),
  )
  let screen = @term_syntax.print_term(
    sd_at_call(tm("\{sd_slice_result(0)} == word(0)")),
  )
  let invalid = "!(\{slices}) || !sd_valid(\{sd_state})"
  let _ = lemma(
    "sd_gate_at_call",
    "∀ state : \{bs}, ∀ input : \{bs}, ∀ dst0 : \{bs}, " +
    words +
    "LENGTH(input) < 2147483648 && LENGTH(dst0) < 2147483648 → ((\{screen}) == !(\{invalid}))",
    seq([
      strip,
      @logic.have(
        "val(\{word(sd_in_size)}) == LENGTH(\{input})",
        seq([@tactics.match_mp_tac(thm("sd_val_word")), @int.asm_arith_tac]),
      ),
      @logic.have(
        "val(\{word(sd_out_size)}) == LENGTH(\{dst})",
        seq([@tactics.match_mp_tac(thm("sd_val_word")), @int.asm_arith_tac]),
      ),
      @tactics.mp_tac(
        at(
          "sd_screen_correct",
          [sd_state, word(sd_in_size), word(sd_out_size)] + args.map(word),
        ),
      ),
      arw([]),
      @tactics.conv_tac(@class.taut),
    ]),
  )
  let _ = lemma(
    "sd_gate_size",
    "∀ n : Num, n < 2147483648 → (word_ilt((word(n) : Word[32]),word(40960)) == (n < 40960))",
    seq([
      strip,
      @simp.asm_simp_tac(ths([@words.thm("WORD_ILT"), thm("sd_ival_word")])),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([@int.thm("INT_OF_NUM_LT")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_zero_length",
    "∀ state : \{bs}, !(LENGTH(state) < 40960) → LENGTH(APPEND(REPLICATE(8,(word(0) : Word[8])),drop(8,state))) == LENGTH(state)",
    seq([
      rw([
        @lists.thm("LENGTH_APPEND"),
        @lists.thm("LENGTH_REPLICATE"),
        thm("length_drop"),
      ]),
      @int.arith_tac,
    ]),
  )
  let small = tm("LENGTH(\{sd_state}) < 40960")
  let bad_hdr = tm("!sd_valid(\{sd_state})")
  let short_crc = tm("sd_at(\{sd_state},24) == 2 && LENGTH(\{crc}) < 8192")
  let bad_sl = tm("!(\{slices})")
  let verdict_zero = lemma(
    "sd_verdict_zero",
    "∀ xs : \{bs}, (sd_verdict(xs) == word(0)) == !sd_valid(xs)",
    seq([
      gen,
      @tactics.mp_tac(at("sd_verdict_correct", [sd_xs])),
      @tactics.conv_tac(@class.taut),
    ]),
  )
  let solve = (c : Control) => {
    seq([
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(ths([@class.taut(tm("∀ p : Bool, !(!p) == p"))])),
      ),
      @tactics.match_mp_tac(thm("sd_" + c.contract().name + "_total")),
      sd_witness([
        "(rest : \{regions})",
        sd_state,
        input,
        dst,
        "(data : \{bs})",
        crc,
      ]),
      @logic.beta_goal(),
      @simp.asm_simp_tac(
        ths(
          [
            "sd_slices_at_call", "sd_crc_at_call", "sd_verdict_correct",
            "sd_gate_size", "sd_clear_view", "sd_zero_length", "sd_room",
            "sd_cell_val",
          ].map(thm) + [verdict_zero, @words.thm("VAL_WORD_0")],
        ),
      ),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
      @int.asm_arith_tac,
    ])
  }
  let _ = lemma(
    "sd_controls_total",
    "sd_controls",
    seq([
      rw([thm("sd_controls")]),
      gen,
      @tactics.disch_then(t => {
        let facts = sd_fields(t)
        let last = facts.pop().unwrap()
        let is_end = tm(
          "(sd_at(\{sd_state},12) == 10 && sd_at(state,32) == 0) || (sd_at(state,12) == 11 && (sd_at(state,32) == 4294967295 || (!(sd_at(state,24) == 0) && sd_at(state,32) == 4294967289)))",
        )
        let choose = @class.taut(
          @bool.mk_imp(
            @kernel.concl(last),
            @bool.mk_imp(
              @bool.mk_neg(small),
              @bool.mk_imp(
                @bool.mk_neg(bad_hdr),
                @bool.mk_imp(
                  @bool.mk_neg(short_crc),
                  @bool.mk_imp(@bool.mk_neg(bad_sl), is_end),
                ),
              ),
            ),
          ),
        )
        let at_end = @bool.undisch(
          @bool.undisch(@bool.undisch(@bool.undisch(@bool.mp(choose, last)))),
        )
        let terminal = @tactics.thenl(
          @tactics.strip_assume_tac(at_end),
          @list.List([solve(Done), solve(Failed), solve(Failed)]),
        )
        let c4 = @tactics.thenl(
          @class.asm_cases_tac(bad_sl),
          @list.List([solve(BadSlices), terminal]),
        )
        let c3 = @tactics.thenl(
          @class.asm_cases_tac(short_crc),
          @list.List([solve(ShortCrc), c4]),
        )
        let c2 = @tactics.thenl(
          @class.asm_cases_tac(bad_hdr),
          @list.List([solve(BadState), c3]),
        )
        seq(
          facts.map(@tactics.assume_tac) +
          [
            @tactics.thenl(
              @class.asm_cases_tac(small),
              @list.List([solve(Short), c2]),
            ),
          ],
        )
      }),
    ]),
    kind="theorem",
  )
}

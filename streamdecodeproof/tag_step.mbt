// A fixed block commits a new Tokens command. A stored block discards
// the unused high bits of its final tag byte before resuming at LEN.

///|
fn sd_tag_choice(path : String) -> Int32 {
  match path {
    "stored" => 0
    "fixed" => 1
    "dynamic" => 2
    _ => 3
  }
}

///|
fn sd_tag_test(path : String) -> String {
  if path == "wait" {
    "true"
  } else {
    "le_bits(\{sd_token_slice()},(p : Num)+1,2) == \{sd_tag_choice(path)}"
  }
}

///|
fn sd_tag_ready() -> @kernel.Thm raise {
  @simp.rewrite_rule(ths([thm("wasm_bool_zero")]))(
    sd_fields(thm("sd_fixed_valid"))[2],
  )
}

///|
fn sd_tag_goal(fixed : Bool) -> @kernel.Term raise {
  let regs = sd_header_image_args()
  let env = @list.List(sd_header_env().map(p => (tm(p.1), tm(p.0))))
  let ws = sd_header_regs() + sd_hdr_initial(2).cells[15:].to_owned()
  let mem = if fixed { sd_fx_after(ws) } else { region(sd_hdr_cells(2, ws)) }
  let eq = @kernel.vsubst(
    env,
    tm("\{sd_hdr_output(2)} == (\{word("rc")},\{mem})"),
  )
  let needs = if fixed {
    " && sd_alphabets(next,fixed_litlen_lengths,fixed_dist_lengths)"
  } else {
    ""
  }
  let progress = tm(
    "∀ next : \{bs}, sd_header_image(\{regs.join(",")})\{needs} → sd_read_move(\{sd_move_args().join(",")})",
  )
  let body = if fixed {
    @bool.mk_conj(tm("!(\{word("rc")} == word(0))"), progress)
  } else {
    progress
  }
  let goal = @bool.list_mk_exists(
    @list.List(regs[2:].to_owned().map(tm)),
    @bool.mk_conj(eq, body),
  )
  @equal.rhs(
    @kernel.concl(
      @simp.rewrite_conv(ths([thm("wasm_bool_zero"), sd_tag_ready()]))(goal),
    ),
  )
}

///|
fn sd_tag_reply(path : String, data : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let actual = sd_header_field_reply(2, path, sd_header_env(), data)
  if path == "wait" {
    return actual
  }
  let a = word("a")
  let nums = sd_numbers(data)
  let small = sd_apply(at("sd_token_small", [a]), nums)
  let flags = [2, 4, 6].map(n => {
    let cond = "word_ilt(\{a},word(\{n}))"
    let yes = sd_tag_choice(path) * 2 < n
    sd_under(
      tm(if yes { cond } else { "!(\{cond})" }),
      nums,
      seq([
        rw([@words.thm("WORD_ILT"), small]),
        @tactics.conv_tac(@words.word_reduce_conv),
        @int.asm_arith_tac,
      ]),
    )
  })
  @simp.rewrite_rule(ths(flags + [sd_tag_ready()]))(actual)
}

///|
fn sd_first_token(
  pos : String,
  ll : String,
  dd : String,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let s = "(next : \{bs})"
  let c = sd_token_slice()
  let ph = "Tokens(sd_at(\{s},16) == 1,\{ll},\{dd})"
  let rule = sd_instance(
    "sd_token_intro_0",
    sd_header_next_env(pos) +
    [
      ("(p : Num)", pos),
      ("(h : \{bs})", "(out : \{bs})"),
      (sd_ll, ll),
      (sd_dd, dd),
    ],
  )
  let token = sd_apply(rule, facts, solve=g => {
    if @logic.head_name(g) != "sd_code_prefix" {
      return sd_header_solve(facts, g)
    }
    let cells = facts.filter(t => @logic.eq_of(@kernel.concl(t), "sd_at"))
    sd_under(
      g,
      sd_numbers(facts),
      seq([
        rw(
          cells +
          ["sd_code_prefix", "dec_misses", "fixed_prefix"].map(thm) +
          [@arith.thm("ADD_CLAUSES")],
        ),
        @int.asm_arith_tac,
      ]),
    )
  })
  sd_under(
    tm(
      "sd_command(\{s},(seed : \{bs}),\{c},(out : \{bs}),NIL,\{pos},\{pos},\{ph})",
    ),
    [],
    seq([
      rw([thm("sd_command")]),
      @tactics.disj2_tac,
      sd_witness([ll, dd]),
      rw([token]),
    ]),
  )
}

///|
fn sd_tag_command(
  path : String,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let c = sd_token_slice()
  let pos = sd_header_end(2)
  let cmd = sd_apply(
    sd_instance("sd_tag_command_\{sd_tag_choice(path)}", [
      ("(win : Num)", "sd_at((view : \{bs}),44)"),
      ("(c : \{bs})", c),
    ]),
    facts,
    solve=g => sd_arithmetic(sd_numbers(facts), g),
  )
  if path == "bad" {
    return sd_header_finish(pos, path, "reject", facts + [cmd])
  }
  let ll = "fixed_litlen_lengths"
  let dd = "fixed_dist_lengths"
  let next = "(next : \{bs})"
  let phase = "Tokens(sd_at(\{next},16) == 1,\{ll},\{dd})"
  let start = sd_first_token(pos, ll, dd, facts)
  let pc = sd_arithmetic(sd_numbers(facts), tm("(p : Num)+3 == \{pos}"))
  let bit = sd_arithmetic(
    sd_numbers(facts),
    tm("stream_bit(\{c},(p : Num)) == sd_at(\{next},16)"),
  )
  sd_header_finish(
    pos,
    path,
    "commit",
    facts + [start, @equal.subs(ths([pc, bit]), cmd)],
    phase~,
  )
}

///|
fn sd_tag_step(path : String) -> Unit raise {
  let pre = sd_header_branch_pre(2, path, sd_tag_test(path))
  let given = sd_header_data(2, path, pre)
  let fixed = path == "fixed"
  let wait = path == "wait"
  let c = sd_token_slice()
  let args = [c, "(p : Num)", word("a")]
  let fields = if wait {
    []
  } else {
    sd_fields(sd_apply(at("sd_tag_bits", args), given))
  }
  let data = given + fields
  let actual = sd_tag_reply(path, data)
  let regs = sd_header_pack(2, path)
  let image = sd_header_image_facts(regs, data, path != "bad")
  let tables = tm(
    "sd_alphabets((next : \{bs}),fixed_litlen_lengths,fixed_dist_lengths)",
  )
  let facts = data +
    image +
    (if fixed { [@kernel.assume_rule(tables)] } else { [] })
  let advance = if fixed || path == "bad" {
    sd_tag_command(path, facts)
  } else {
    let pos = if path == "stored" {
      sd_header_begin(3)
    } else {
      sd_header_end(2)
    }
    let aligned = if path == "stored" {
      let law = sd_instance("sd_align_span", [
        ("(q : Num)", "dec_bits((t : StreamDecState))"),
      ])
      let span = facts.filter(t => {
          @logic.head_name(@kernel.concl(t)) == "sd_read_span"
        })[0]
      let length = sd_arithmetic(
        sd_numbers(facts),
        tm("val(\{word("g")}) == 3"),
      )
      sd_fields(@bool.mp(law, @equal.subs(ths([length]), span)))
    } else {
      []
    }
    let mode = if wait { 2 } else if path == "stored" { 3 } else { 5 }
    let support = sd_header_continue(mode, pos, facts + aligned)
    sd_header_finish(pos, path, "saved", facts + aligned + support)
  }
  let req = if fixed {
    @bool.mk_conj(@kernel.concl(image[0]), tables)
  } else {
    @kernel.concl(image[0])
  }
  let progress = @bool.gen(
    tm("(next : \{bs})"),
    @bool.disch(
      req,
      sd_fields(@kernel.assume_rule(req)).fold(init=advance, (t, h) => {
        @bool.prove_hyp(h, t)
      }),
    ),
  )
  let claim = sd_under(
    sd_tag_goal(fixed),
    [],
    seq([
      seq(regs.map(t => @tactics.exists_tac(t))),
      @tactics.accept_tac(
        @bool.conj(
          actual,
          if fixed {
            @bool.conj(
              sd_under(
                tm("!(\{word("word(8)")} == word(0))"),
                [],
                @tactics.conv_tac(@words.word_reduce_conv),
              ),
              progress,
            )
          } else {
            progress
          },
        ),
      ),
    ]),
  )
  let result = if fixed {
    @bool.disj2(sd_tag_goal(false), claim)
  } else {
    @bool.disj1(claim, sd_tag_goal(true))
  }
  let proof = @bool.gen_all(@bool.disch(pre, result))
  sd_closed("sd_tag_move_\{path}", @kernel.concl(proof), proof)
}

///|
fn sd_tag_steps() -> Unit raise {
  for path in ["wait", "stored", "dynamic", "bad", "fixed"] {
    sd_tag_step(path) catch {
      e => raise Failure("tag " + path + " " + e.to_string())
    }
  }
}

///|
fn sd_tag_point() -> Unit raise {
  sd_header_point_rule(2, facts => {
    sd_header_field_select(2, facts, data => {
      let sizes = sd_numbers(data)
      let v = sd_arithmetic(sizes, tm("val(\{word("g")}) == 3"))
      let a = sd_apply(
        at("sd_tag_bits", [sd_token_slice(), "(p : Num)", word("a")]),
        data.map(t => @equal.subs(ths([v]), t)),
      )
      let paths = ["stored", "fixed", "dynamic", "bad"]
      let choices = sd_arithmetic(
        sd_fields(a),
        tm(paths.map(sd_tag_test).join(" || ")),
      )
      sd_disjoin(choices, 0, (i, h) => {
        sd_apply(sd_instance("sd_tag_move_" + paths[i], []), data + [h])
      })
    })
  })
}

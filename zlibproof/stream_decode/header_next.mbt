// The new command begins with an empty prefix, or continues with the
// exact partial field returned by the reader.

///|
fn sd_header_next_env(pos : String) -> Array[(String, String)] {
  [
    (sd_state, "(next : \{bs})"),
    ("(c : \{bs})", sd_token_slice()),
    ("(q : Num)", pos),
  ]
}

///|
fn sd_header_new_prefix(
  mode : Int32,
  pos : String,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let rule = sd_instance("sd_header_stage_\{mode}", sd_header_next_env(pos))
  let solve = (g : @kernel.Term) => sd_header_solve(facts, g)
  let stage = if mode == 4 {
    @basics.dest_imp(@kernel.concl(rule)).0
  } else {
    @equal.rhs(@kernel.concl(sd_apply(rule, facts, solve~)))
  }
  let result = sd_fill(stage, facts, g => {
    let key = @logic.head_name(g)
    if key == "sd_widths" || key == "sd_canonical" || key == "sd_rle_prefix" {
      let cells = facts.filter(t => {
        @logic.eq_of(@kernel.concl(t), "sd_at") &&
        @basics.aconv(
          parts(@equal.lhs(@kernel.concl(t)))[0],
          tm("(next : \{bs})"),
        )
      })
      return sd_under(
        g,
        [],
        seq([
          rw(cells),
          @tactics.first(@list.List(facts.map(t => @tactics.accept_tac(t)))),
        ]),
      )
    }
    if key != "sd_field_prefix" {
      return solve(g)
    }
    let eq = @simp.pure_once_rewrite_conv(ths([thm("sd_field_prefix")]))(g)
    let proof = sd_fill(@equal.rhs(@kernel.concl(eq)), facts, solve)
    @kernel.eq_mp(@equal.sym(eq), proof)
  })
  if mode == 4 {
    @bool.mp(rule, result)
  } else {
    @kernel.eq_mp(@equal.sym(sd_apply(rule, facts, solve~)), result)
  }
}

///|
fn sd_header_command_at(
  p : String,
  pos : String,
  prefix_ : @kernel.Thm,
) -> @kernel.Thm raise {
  let goal = tm(
    "sd_command((next : \{bs}),(seed : \{bs}),\{sd_token_slice()},(out : \{bs}),NIL,\{p},\{pos},Header)",
  )
  sd_under(goal, [], rw([thm("sd_command"), prefix_]))
}

///|
fn sd_header_continue(
  mode : Int32,
  pos : String,
  facts : Array[@kernel.Thm],
) -> Array[@kernel.Thm] raise {
  let prefix_ = sd_header_new_prefix(mode, pos, facts)
  let cmd = sd_header_command_at("(p : Num)", pos, prefix_)
  let env = sd_header_next_env(pos)
  let solve = (g : @kernel.Term) => sd_header_solve(facts, g)
  if mode == 4 {
    let stored = sd_apply(
      sd_instance(
        "sd_stored_command",
        env +
        [
          ("(win : Num)", "sd_at((view : \{bs}),44)"),
          ("(h : \{bs})", "(out : \{bs})"),
          ("(part : \{bs})", "(NIL : \{bs})"),
        ],
      ),
      [prefix_] + facts,
      solve~,
    )
    let goal = tm(
      "sd_read_ahead((seed : \{bs}),sd_at((view : \{bs}),44),\{sd_token_slice()},(out : \{bs}),(p : Num),Header,\{pos})",
    )
    let ahead = sd_under(
      goal,
      [],
      seq([
        rw([thm("sd_read_ahead")]),
        gen,
        rw([stored]),
        @class.cond_cases_tac,
        rw(sd_bad_cursor()),
        @int.arith_tac,
      ]),
    )
    return [cmd, ahead]
  }
  let stage = sd_apply(
    sd_instance("sd_header_stage_\{mode}", env),
    facts,
    solve~,
  )
  let law = sd_instance(
    "sd_header_ahead_\{mode}",
    env + [("(win : Num)", "sd_at((view : \{bs}),44)")],
  )
  [cmd] +
  sd_fields(sd_apply(law, facts + sd_fields(@kernel.eq_mp(stage, prefix_))))
}

///|
fn sd_header_finish(
  pos : String,
  path : String,
  kind : String,
  facts : Array[@kernel.Thm],
  phase~ : String = "Header",
) -> @kernel.Thm raise {
  let code = word("word(\{sd_header_ret(path)})")
  let env = if path == "stored" {
    [(word("r"), word("word(0)")), (word("w"), word("word(0)"))]
  } else {
    []
  }
  let rule = sd_instance(
    "sd_move_" + kind,
    env +
    [
      ("(phase : Phase)", "Header"),
      ("(ph1 : Phase)", phase),
      ("(q : Num)", pos),
      (word("rc"), code),
    ],
  )
  let nums = sd_numbers(facts)
  sd_apply(rule, facts, solve=g => {
    sd_under(
      g,
      nums,
      seq([
        @tactics.conv_tac(@words.word_reduce_conv),
        rw([]),
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(
          @logic.solve(
            @tactics.first(@list.List(facts.map(t => @tactics.accept_tac(t)))),
          ),
        ),
        @tactics.try_tac(
          @logic.solve(rw(facts.filter(t => @basics.is_eq(@kernel.concl(t))))),
        ),
        @int.asm_arith_tac,
      ]),
    )
  })
}

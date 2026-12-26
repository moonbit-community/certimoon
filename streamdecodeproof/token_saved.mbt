// Recover the exact token witness for a successful or partial read.
// A full length field starts a new Huffman prefix. A full distance
// field instead transfers control to the match emitter.

///|
fn sd_token_position(sub : Int32) -> String {
  "\{sd_token_bit(sub)}+val(\{word("g")})"
}

///|
fn sd_token_target_env(sub : Int32) -> Array[(String, String)] {
  [
    (sd_state, "(next : \{bs})"),
    ("(c : \{bs})", sd_token_slice()),
    ("(h : \{bs})", "(out : \{bs})"),
    ("(q : Num)", sd_token_position(sub)),
  ]
}

///|
fn sd_token_next(
  sub : Int32,
  path : String,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let (mode, env) = match path {
    "wait" => (sub, [])
    "literal" => (1, [])
    "length" =>
      (2, [("(i : Num)", "(idx : Num)"), ("(a : Num)", sd_token_position(sub))])
    "count" => (3, [])
    "distance" =>
      (4, [("(j : Num)", "(idx : Num)"), ("(b : Num)", sd_token_position(sub))])
    _ => (5, [])
  }
  let intro = sd_instance(
    "sd_token_intro_\{mode}",
    sd_token_target_env(sub) + env,
  )
  let nums = sd_numbers(facts)
  let cells = facts.filter(t => @logic.eq_of(@kernel.concl(t), "sd_at"))
  let data = facts.filter(t => {
    @basics.is_eq(@kernel.concl(t)) &&
    @logic.head_name(@equal.lhs(@kernel.concl(t))) == "val"
  })
  let ring = @bool.conjunct2(
    at("sd_hist_len", ["LENGTH((out : \{bs}))+LENGTH((seed : \{bs}))", "0"]),
  )
  let solve = (g : @kernel.Term) => {
    sd_under(
      g,
      nums + [ring],
      seq([
        @tactics.try_tac(
          @logic.solve(
            rw(
              cells +
              data +
              facts.filter(t => @logic.eq_of(@kernel.concl(t), "decode_symbol")),
            ),
          ),
        ),
        @int.asm_arith_tac,
      ]),
    )
  }
  let more = (goal : @kernel.Term) => {
    let name = @logic.head_name(goal)
    if name != "sd_code_prefix" && name != "sd_field_prefix" {
      return solve(goal)
    }
    let eq = @simp.pure_once_rewrite_conv(ths([thm(name)]))(goal)
    let rules = cells +
      data +
      ["fixed_prefix", "le_bits", "dec_misses"].map(thm) +
      [@arith.thm("ADD_CLAUSES")]
    let answer = sd_fill(@equal.rhs(@kernel.concl(eq)), facts, g => {
      sd_under(
        g,
        nums,
        seq([
          @tactics.try_tac(@logic.solve(rw(rules))),
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          rw(rules),
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          @tactics.first(@list.List(facts.map(t => @tactics.accept_tac(t)))),
        ]),
      )
    })
    @kernel.eq_mp(@equal.sym(eq), answer)
  }
  sd_apply(intro, facts, solve=more)
}

///|
fn sd_token_phase() -> String {
  "Tokens(sd_at((view : \{bs}),16) == 1,(ll : \{sd_ns}),(dd : \{sd_ns}))"
}

///|
fn sd_token_saved(
  sub : Int32,
  path : String,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let tok = sd_token_next(sub, path, facts)
  let ll = "(ll : \{sd_ns})"
  let dd = "(dd : \{sd_ns})"
  let view = "(view : \{bs})"
  let next = "(next : \{bs})"
  let pos = sd_token_position(sub)
  let phase = sd_token_phase()
  let goal = tm(
    "sd_command(\{next},(seed : \{bs}),\{sd_token_slice()},(out : \{bs}),NIL,(p : Num),\{pos},\{phase})",
  )
  let same = sd_fill(tm("sd_at(\{next},16) == sd_at(\{view},16)"), facts, g => {
    raise Failure(@logic.show(g))
  })
  let same_win = sd_fill(tm("sd_at(\{next},44) == sd_at(\{view},44)"), facts, g => {
    raise Failure(@logic.show(g))
  })
  let command = sd_under(
    goal,
    [],
    seq([
      rw([thm("sd_command")]),
      @tactics.disj2_tac,
      sd_witness([ll, dd]),
      rw([same, tok]),
    ]),
  )
  let env = sd_token_target_env(sub)
  let nums = sd_numbers(facts)
  let ahead = (name : String) => {
    @equal.subs(
      ths([same, same_win]),
      sd_apply(sd_instance(name, env), facts + [tok], solve=g => {
        sd_arithmetic(nums, g)
      }),
    )
  }
  let support = [command, ahead("sd_token_ahead")] +
    (if path == "wait" { [ahead("sd_token_needs_bit")] } else { [] })
  let fields = facts.filter(t => @logic.eq_of(@kernel.concl(t), "sd_at"))
  let rc = @term_syntax.print_term(sd_token_pack(sub, path)[0])
  let rule = sd_instance("sd_move_saved", [
    ("(phase : Phase)", phase),
    ("(q : Num)", pos),
    (word("rc"), rc),
  ])
  sd_apply(rule, facts + support, solve=g => {
    sd_under(
      g,
      nums,
      seq([
        @tactics.try_tac(
          @logic.solve(
            rw(
              support +
              facts.filter(t => {
                @basics.is_eq(@kernel.concl(t)) &&
                @kernel.type_of(@equal.lhs(@kernel.concl(t))) ==
                @kernel.type_of(tm(word("n")))
              }),
            ),
          ),
        ),
        @tactics.conv_tac(@words.word_reduce_conv),
        rw([]),
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
        rw(fields + [thm("sd_priority")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        rw([]),
        @tactics.first(
          @list.List((facts + support).map(t => @tactics.accept_tac(t))),
        ),
      ]),
    )
  })
}

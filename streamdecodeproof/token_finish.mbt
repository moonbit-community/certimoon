// Rejections preserve the amount of input read, even when the search
// discovers an empty distance alphabet before consuming another bit.

///|
fn sd_token_reject(
  sub : Int32,
  path : String,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let pos = sd_token_position(sub)
  let last = "sd_at((view : \{bs}),16) == 1"
  let sym = sd_token_tag(path)
  let q = if path == "invalid" { "0" } else { pos }
  let name = if sub == 0 {
    "sd_token_bad_code"
  } else if sub == 3 {
    "sd_token_bad_distance"
  } else {
    "sd_token_too_far"
  }
  let env = [
    ("(last : Bool)", last),
    ("(win : Num)", "sd_at((view : \{bs}),44)"),
    ("(c : \{bs})", sd_token_slice()),
    ("(h : \{bs})", "(out : \{bs})"),
  ]
  let selected = if sub == 0 {
    [("(sym : Num)", sym), ("(q : Num)", q)]
  } else if sub == 3 {
    [("(j : Num)", sym), ("(b : Num)", q)]
  } else {
    []
  }
  let nums = sd_numbers(facts)
  let disjs = facts.filter(t => @basics.is_disj(@kernel.concl(t)))
  let reject = sd_apply(sd_instance(name, env + selected), facts, solve=g => {
    sd_arithmetic(nums + disjs, g)
  })
  let rule = sd_instance("sd_move_reject", [
    ("(phase : Phase)", sd_token_phase()),
    ("(q : Num)", pos),
    (word("rc"), word("word(11)")),
  ])
  let cells = facts.filter(t => @logic.eq_of(@kernel.concl(t), "sd_at"))
  sd_apply(rule, facts + [reject], solve=g => {
    sd_under(
      g,
      nums,
      seq([
        @tactics.conv_tac(@words.word_reduce_conv),
        rw(cells + [thm("sd_priority")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        rw([]),
        @int.asm_arith_tac,
      ]),
    )
  })
}

///|
fn sd_token_eob(data : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let view = "(view : \{bs})"
  let next = "(next : \{bs})"
  let pos = sd_token_position(0)
  let last = "sd_at(\{view},16) == 1"
  let common = [
    ("(last : Bool)", last),
    ("(win : Num)", "sd_at(\{view},44)"),
    ("(c : \{bs})", sd_token_slice()),
    ("(h : \{bs})", "(out : \{bs})"),
    ("(q : Num)", pos),
  ]
  let end_ = sd_apply(sd_instance("sd_token_end_block", common), data, solve=g => {
    sd_arithmetic(sd_numbers(data), g)
  })
  let var_ = tm(next)
  let rc = sd_token_pack(0, "end")[0]
  sd_decide(tm(last), (done, test_) => {
    let ph = if done { 10 } else { 2 }
    let code = word("word(\{ph})")
    let value = sd_under(
      @basics.mk_eq(rc, tm(code)),
      [],
      seq([
        rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
        @tactics.conv_tac(@words.word_reduce_conv),
        rw([test_]),
        @tactics.conv_tac(@words.word_reduce_conv),
        rw([]),
      ]),
    )
    let image = sd_token_image_rule(0, "end", data, finish=ph)
    let facts = data + image
    let nums = sd_numbers(facts)
    let order = sd_arithmetic(nums, tm("(p : Num) < \{pos}"))
    let fresh = if done {
      []
    } else {
      let cmd = tm(
        "sd_command(\{next},(seed : \{bs}),\{sd_token_slice()},(out : \{bs}),NIL,\{pos},\{pos},Header)",
      )
      let cells = facts.filter(t => @logic.eq_of(@kernel.concl(t), "sd_at"))
      [
        sd_under(
          cmd,
          nums,
          seq([
            rw([thm("sd_command")]),
            @tactics.disj1_tac,
            rw([thm("sd_header_prefix")] + cells),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            rw(
              [
                thm("sd_field_prefix"),
                thm("le_bits"),
                @arith.thm("ADD_CLAUSES"),
              ] +
              cells,
            ),
            @int.asm_arith_tac,
          ]),
        ),
      ]
    }
    let rule = sd_instance(
      if done {
        "sd_move_done"
      } else {
        "sd_move_commit"
      },
      [
        ("(phase : Phase)", sd_token_phase()),
        ("(ph1 : Phase)", "Header"),
        ("(q : Num)", pos),
        (word("rc"), code),
      ],
    )
    let outcome = sd_apply(
      rule,
      facts + fresh + [order, @simp.rewrite_rule(ths([test_]))(end_)],
      solve=g => {
        sd_under(
          g,
          nums,
          seq([
            @tactics.try_tac(
              @logic.solve(rw([test_, @simp.rewrite_rule(ths([test_]))(end_)])),
            ),
            @tactics.conv_tac(@words.word_reduce_conv),
            rw([]),
            @int.asm_arith_tac,
          ]),
        )
      },
    )
    let ok = @bool.gen(var_, @bool.disch(@kernel.concl(image[0]), outcome))
    @equal.subs(ths([@equal.sym(value)]), ok)
  })
}

///|
fn sd_token_branch(sub : Int32, path : String) -> Unit raise {
  let pre = sd_token_case_pre(sub, path)
  let data = sd_token_data(sub, path, pre)
  let complete = data + sd_token_totals(sub, path, data)
  let result = sd_token_reply(sub, path, complete)
  let proof = if path == "end" {
    sd_token_eob(complete)
  } else {
    let image = sd_token_image_rule(sub, path, complete)
    let next = if ["invalid", "reserved", "far"].contains(path) {
      sd_token_reject(sub, path, complete + image)
    } else {
      sd_token_saved(sub, path, complete + image)
    }
    @bool.gen(tm("(next : \{bs})"), @bool.disch(@kernel.concl(image[0]), next))
  }
  let claim = sd_under(
    sd_token_goal(),
    [],
    seq([
      seq(sd_token_pack(sub, path).map(t => @tactics.exists_tac(t))),
      @tactics.accept_tac(@bool.conj(result, proof)),
    ]),
  )
  let answer = @bool.gen_all(@bool.disch(pre, claim))
  assert_true(@kernel.hyp(answer).is_empty())
  @logic.record("sd_token_move_\{sub}_\{path}", answer, kind="theorem")
}

///|
fn sd_token_inputs() -> Unit raise {
  for
    (k, path) in [
      (0, "end"),
      (0, "literal"),
      (0, "length"),
      (0, "wait"),
      (0, "invalid"),
      (0, "reserved"),
      (2, "wait"),
      (2, "count"),
      (3, "distance"),
      (3, "wait"),
      (3, "invalid"),
      (3, "reserved"),
      (4, "wait"),
      (4, "match"),
      (4, "far"),
    ] {
    sd_token_branch(k, path) catch {
      e => raise Failure("token subphase \{k}, \{path} " + e.to_string())
    }
  }
}

// Read a fresh CL symbol. A repeat borrows the reservoir returned by
// the search and can therefore finish without claiming another byte.

///|
fn sd_rle_symbol_env() -> Array[(String, String)] {
  ["u", "r", "w", "a", "g"].map(t => (word(t), word("h" + t)))
}

///|
fn sd_rle_code_end() -> String {
  "(a : Num)+val(\{word("hg")})"
}

///|
fn sd_rle_search_env() -> Array[(String, String)] {
  sd_header_span_env(sd_rle_code_end()) +
  [
    (sd_state, "(view : \{bs})"),
    ("(p : Num)", "(a : Num)"),
    ("(lens : \{sd_ns})", sd_rle_old_tree()),
    ("(limit : Num)", "7"),
    ("(rows : \{bs})", sd_rle_cl_bytes()),
    (word("cap"), word("word(19)")),
  ]
}

///|
fn sd_rle_search_reply(
  path : String,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let base = sd_rle_call_env() + sd_rle_symbol_env()
  let env = if path == "code" || path == "invalid" {
    base
  } else {
    base + [(word("sym"), word("word((sym : Num))"))]
  }
  let small = if path == "code" || path == "invalid" {
    []
  } else {
    [
      sd_apply(at("sd_val_word", ["(sym : Num)"]), facts, solve=g => {
        sd_arithmetic(sd_numbers(facts), g)
      }),
    ]
  }
  let law = @simp.pure_rewrite_rule(ths([thm("sd_cell_val")] + small))(
    sd_instance("sd_rle_symbol_" + path, env),
  )
  let fresh = sd_rle_held(false, facts)
  let flag = sd_fill(tm("\{sd_rle_at(104)} == 0"), facts, g => {
    raise Failure(@logic.show(g))
  })
  let empty = @equal.ap_term(@kernel.rator(tm(word("word(0)"))), flag)
  sd_apply(law, facts + fresh + [empty], solve=g => sd_under(g, [], rw([])))
}

///|
fn sd_rle_symbol_continue(
  sym : String,
  facts : Array[@kernel.Thm],
  transition : @kernel.Thm,
) -> @kernel.Thm raise {
  let k = "sd_repeat_bits(\{sym})"
  let pos = sd_rle_code_end()
  let need = word("word(\{k})")
  let env = sd_header_span_env(pos) + [("(p : Num)", pos), (word("need"), need)]
  let limit = @bool.conjunct1(at("sd_repeat_limit", [sym]))
  let size = sd_apply(at("sd_val_word", [k]), [], solve=g => {
    sd_arithmetic([limit], g)
  })
  let law = @simp.pure_rewrite_rule(ths([size]))(
    sd_instance("sd_extra_span", env),
  )
  let read = sd_apply(law, facts, solve=g => sd_arithmetic([limit], g))
  sd_rle_extra_select(7, sym, pos, facts, read, [transition])
}

///|
fn sd_rle_search_terminal(
  path : String,
  reply : @kernel.Thm,
  facts : Array[@kernel.Thm],
  full : @kernel.Thm,
) -> @kernel.Thm raise {
  let b = sd_rle_code_end()
  let params = sd_rle_symbol_env() + [("(q : Num)", b)]
  let history = sd_fields(
    sd_apply(sd_instance("sd_rle_transport", params), facts, solve=g => {
      sd_arithmetic(sd_numbers(facts), g)
    }),
  )
  let tree = history.last().unwrap()
  let rewrite = @simp.pure_rewrite_rule(ths([@equal.sym(tree)]))
  let data = facts + history + facts.map(rewrite)
  if path == "code" {
    return sd_rle_emit(7, path, reply, data, params)
  }
  let sym = "(sym : Num)"
  let value = word("word(\{sym})")
  let here = sd_token_slice().replace_all(old=word("u"), new=word("hu"))
  if path == "invalid" || path == "zero" {
    let zero = sd_rle_zero_run().replace_all(old=sd_token_slice(), new=here)
    let rules = if path == "zero" {
      [
        sd_arithmetic(sd_numbers(data), tm("\{sym} == 16")),
        sd_arithmetic(sd_numbers(data), tm("LENGTH((lens : \{sd_ns})) == 0")),
      ]
    } else {
      []
    }
    let reject = sd_under(
      tm(zero),
      [],
      seq([
        gen,
        rw(
          [
            rewrite(full),
            thm("read_run"),
            thm("length_run"),
            @pair.thm("FST"),
            @pair.thm("SND"),
          ] +
          rules,
        ),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        rw([]),
        @class.cond_cases_tac,
        rw([]),
      ]),
    )
    return sd_rle_emit(7, "bad", reply, data + [reject], params)
  }
  let size = sd_apply(at("sd_val_word", [sym]), [], solve=g => {
    sd_arithmetic(sd_numbers(data), g)
  })
  let bit = sd_under(
    tm("sd_repeat_bits(val(\{value})) == 0"),
    [],
    rw([
      size,
      thm("sd_repeat_bits"),
      sd_arithmetic(sd_numbers(data), tm("\{sym} < 16")),
    ]),
  )
  let read = sd_fill(
    tm(
      "decode_symbol(\{here},(a : Num),\{sd_rle_old_tree()},7) == (\{sym},\{b})",
    ),
    data,
    g => raise Failure(@logic.show(g)),
  )
  let actual = @equal.subs(ths([@equal.sym(size)]), rewrite(read))
  let first = sd_arithmetic(
    sd_numbers(data) + [size],
    tm("val(\{value}) == 16 → !(\{sd_rle_at(100)} == 0)"),
  )
  let extra = sd_under(
    tm(
      "val(\{word("word(0)")}) == le_bits(\{here},\{b},sd_repeat_bits(val(\{value})))",
    ),
    [],
    rw([bit, thm("le_bits"), @words.thm("VAL_WORD_0")]),
  )
  sd_rle_emit(
    7,
    "run",
    reply,
    data + [actual, size, first, bit, extra],
    params +
    [(word("sym"), value), (word("extra"), word("word(0)")), ("(b : Num)", b)],
  )
}

///|
fn sd_rle_search_hit(
  facts : Array[@kernel.Thm],
  branch_ : @kernel.Thm,
) -> @kernel.Thm raise {
  let sym = "(sym : Num)"
  let more = sd_fields(branch_)
  let input = facts + more
  let args = sd_rle_search_env() + sd_rle_symbol_env()
  let hit = sd_apply(sd_instance("sd_span_symbol_hit", args), input, solve=g => {
    sd_arithmetic(sd_numbers(input), g)
  })
  let len = @bool.conjunct1(
    at("sd_cl_lengths_limit", [sd_rle_prior(), "(p : Num)+3+14", sd_rle_at(96)]),
  )
  let bound = @equal.subs(ths([len]), more[1])
  let data = input + sd_fields(hit) + [bound]
  let index = sd_rle_at(100)
  sd_decide(tm("\{sym} == 16 && \{index} == 0"), (zero, test_) => {
    if zero {
      let all = data + sd_fields(test_)
      return sd_rle_search_terminal(
        "zero",
        sd_rle_search_reply("zero", all),
        all,
        more[3],
      )
    }
    sd_decide(tm("\{sym} < 16"), (literal, small) => {
      if literal {
        return sd_rle_search_terminal(
          "literal",
          sd_rle_search_reply("literal", data + [small]),
          data + [small],
          more[3],
        )
      }
      let previous = sd_under(
        tm("\{sym} == 16 → !(\{index} == 0)"),
        [],
        seq([
          @tactics.mp_tac(test_),
          g => @tactics.accept_tac(@class.taut(g.1))(g),
        ]),
      )
      let lower = sd_arithmetic([small], tm("16 <= \{sym}"))
      let all = data + [previous, lower]
      sd_rle_symbol_continue(sym, all, sd_rle_search_reply("repeat", all)) catch {
        e => raise Failure("extra " + e.to_string())
      }
    })
  })
}

///|
fn sd_rle_search_select(facts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let lookup = sd_apply(
    at("sd_cl_search_table", ["(view : \{bs})", sd_rle_old_tree()]),
    facts,
  )
  let read = sd_apply(
    sd_instance("sd_symbol_span", sd_rle_search_env()),
    facts + sd_fields(lookup),
    solve=g => sd_arithmetic([], g),
  )
  sd_choose_rows(read, sd_rle_symbol_env().map(t => t.1), 0, body => {
    let h = sd_fields(body)
    let before = facts + h[:4].to_owned()
    let bound = tm("val(FST(\{sd_rle_search()})) <= val(\{word("len")})")
    let goal = @kernel.vsubst(
      @list.List(sd_rle_call_env().map(t => (tm(t.1), tm(t.0)))),
      bound,
    )
    sd_disjoin(h[4], 0, (i, choice) => {
      let result = (
        tag : String,
        eq : @kernel.Thm,
        finish : () -> @kernel.Thm raise,
      ) => {
        let used = sd_under(
          goal,
          [],
          seq([
            rw([thm("sd_cell_val"), eq, @pair.thm("FST")]),
            @tactics.accept_tac(sd_unfold("sd_read_span", h[0])[2]),
          ]),
        )
        @bool.conj(
          used,
          finish() catch {
            e => raise Failure(tag + " " + e.to_string())
          },
        )
      }
      if i == 2 {
        return sd_recover(choice, hit => {
          result("hit", @bool.conjunct1(hit), () => {
            sd_rle_search_hit(before, hit)
          })
        })
      }
      let fields = sd_fields(choice)
      let flag = if i == 1 {
        [@simp.rewrite_rule(ths([fields[0], @pair.thm("SND")]))(h[3])]
      } else {
        []
      }
      let data = before + fields + flag
      let path = if i == 0 { "invalid" } else { "code" }
      result(path, fields[0], () => {
        sd_rle_search_terminal(
          path,
          sd_rle_search_reply(path, data),
          data,
          fields[1],
        )
      })
    })
  })
}

///|
fn sd_header_symbol_point() -> Unit raise {
  sd_header_point_rule(7, facts => sd_rle_start(7, facts, sd_rle_search_select))
}

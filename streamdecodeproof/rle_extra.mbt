// Transport the previously decoded repeat symbol across any additional
// bytes fetched for the extra field. Both entry paths now share one
// continuation test.

///|
fn sd_rle_old_tree() -> String {
  sd_header_tree("(view : \{bs})", sd_rle_prior())
}

///|
fn sd_rle_span_data(
  pos : String,
  facts : Array[@kernel.Thm],
) -> Array[@kernel.Thm] raise {
  let rule = sd_instance("sd_rle_transport", [("(q : Num)", pos)])
  let (data, tree) = @bool.conj_pair(
    sd_apply(rule, facts, solve=g => sd_arithmetic(sd_numbers(facts), g)),
  )
  sd_fields(data) + [tree]
}

///|
fn sd_rle_grow_symbol(
  sym : String,
  b : String,
  pos : String,
  old : String,
  from : String,
  facts : Array[@kernel.Thm],
  tree : @kernel.Thm,
) -> @kernel.Thm raise {
  let c = "APPEND((base : \{bs}),\{old})"
  let a = "(a : Num)"
  let env = sd_header_span_env(pos) + [("(x : \{bs})", old)]
  let args = env.map(t => if t.0 == "(q : Num)" { (t.0, from) } else { t })
  let bytes = sd_apply(sd_instance("sd_read_bytes", args), facts)
  sd_recover(bytes, body => {
    let ext = sd_apply(
      at("sd_symbol_extension", [
        c,
        "(a : \{bs})",
        a,
        sd_rle_old_tree(),
        "7",
        sym,
        b,
      ]),
      facts,
      solve=g => sd_arithmetic(sd_numbers(facts), g),
    )
    @equal.subs(
      ths([@equal.sym(sd_fields(body)[2]), @equal.sym(tree)]),
      sd_fields(ext)[2],
    )
  })
}

///|
fn sd_rle_held(
  field : Bool,
  facts : Array[@kernel.Thm],
) -> Array[@kernel.Thm] raise {
  let off = if field { 76 } else { 68 }
  let value = sd_rle_at(off - 4)
  let width = sd_rle_at(off)
  let zero = sd_arithmetic(sd_numbers(facts), tm("\{width} == 0"))
  let limit = sd_fill(tm("\{value} < EXP(2,\{width})"), facts, g => {
    raise Failure(@logic.show(g))
  })
  let empty = sd_arithmetic(
    [@simp.rewrite_rule(ths([zero, @arith.thm("EXP")]))(limit)],
    tm("\{value} == 0"),
  )
  [zero, empty] +
  [value, width].map(t => {
    @equal.ap_term(
      @kernel.rator(tm(word("word(0)"))),
      if t == value {
        empty
      } else {
        zero
      },
    )
  })
}

///|
fn sd_rle_extra_select(
  phase : Int32,
  sym : String,
  b : String,
  facts : Array[@kernel.Thm],
  read : @kernel.Thm,
  setup : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let saved = phase == 8
  let selected = word("word(\{sym})")
  let pos = "\{b}+val(\{word("g")})"
  let wm = sd_apply(at("sd_val_word", [sym]), [], solve=g => {
    sd_arithmetic(sd_numbers(facts), g)
  })
  let normalize = @simp.pure_rewrite_rule(ths([wm, thm("sd_cell_val")]))
  let new_ = if saved {
    sd_rle_call_env() + [(word("sym"), selected)]
  } else {
    let vars = ["hu", "hr", "hw", "word(0)", "word(0)", "word(0)", "word(0)"]
    sd_rle_call_env()[7:].to_owned() +
    sd_hdr_words[:7].to_owned().mapi((i, x) => (word(x), word(vars[i]))) +
    [(word("sym"), selected)]
  }
  sd_recover(read, body => {
    let pieces = sd_fields(body)
    let data = facts + pieces[:pieces.length() - 1].to_owned() + [wm]
    let history = sd_rle_span_data(pos, data)
    let old = if saved {
      "(x : \{bs})"
    } else {
      "take(val(\{word("hu")}),(chunk : \{bs}))"
    }
    let from = if saved { "dec_bits((t : StreamDecState))" } else { b }
    let symbol = sd_rle_grow_symbol(
      sym,
      b,
      pos,
      old,
      from,
      data,
      history.last().unwrap(),
    )
    let bits = sd_arithmetic(sd_numbers(facts), tm("0 < \{b}"))
    let values = data + history + [symbol, bits]
    sd_disjoin(pieces.last().unwrap(), 0, (j, test_) => {
      let wait = j == 1
      let choices = if wait {
        sd_fields(test_)
      } else if saved {
        let v = @simp.rewrite_rule(ths([@equal.gsym(@words.thm("VAL_EQ"))]))(
          test_,
        )
        let size = @bool.conjunct2(
          @bool.mp(
            at("sd_repeat_read_size", [selected]),
            sd_arithmetic(sd_numbers(values), tm("16 <= val(\{selected})")),
          ),
        )
        [@equal.subs(ths([normalize(size)]), v)]
      } else {
        [test_]
      }
      let partial = values + choices
      let nums = sd_numbers(partial)
      let side = sd_arithmetic(nums, tm("16 <= \{sym}"))
      let limit = @bool.conjunct1(at("sd_repeat_limit", [sym]))
      let acc = "val(\{word("a")})"
      let g = "val(\{word("g")})"
      let bound = sd_under(
        tm("EXP(2,\{g}) <= 128"),
        [choices[0], limit],
        seq([
          rw([arith("128 == EXP(2,7)"), @arith.thm("LE_EXP")]),
          @int.asm_arith_tac,
        ]),
      )
      let small = sd_arithmetic(
        nums + [bound, at("le_bits_bound", [g, sd_token_slice(), b])],
        tm("\{acc} < 2147483648"),
      )
      let held = if saved { sd_rle_held(true, facts) } else { [] }
      let law = normalize(
        sd_instance(
          if wait {
            "sd_rle_extra_wait"
          } else {
            "sd_rle_extra_done"
          },
          new_,
        ),
      )
      let native = sd_apply(law, partial + held + [side, small], solve=t => {
        sd_under(t, [], rw([]))
      })
      let actual = if saved { native } else { @kernel.trans(setup[0], native) }
      let params = [
        (word("sym"), selected),
        ("(b : Num)", b),
        ("(q : Num)", pos),
        (word("extra"), word("a")),
      ]
      let done = if wait {
        []
      } else {
        let bits_ = pieces[pieces.length() - 2]
        [
          @equal.subs(ths([choices[0]]), bits_),
          sd_arithmetic(nums, tm("dec_bits((t : StreamDecState)) < \{pos}")),
        ]
      }
      let code = @equal.subs(ths([@equal.sym(wm)]), symbol)
      let first = sd_fill(
        tm("\{sym} == 16 → !(\{sd_rle_at(100)} == 0)"),
        facts,
        t => raise Failure(@logic.show(t)),
      )
      let previous = @equal.subs(ths([@equal.sym(wm)]), first)
      sd_rle_emit(
        phase,
        if wait {
          "extra"
        } else {
          "run"
        },
        actual,
        partial + done + [code, side, previous],
        params,
      )
    })
  })
}

///|
fn sd_rle_saved_select(facts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let s = sd_rle_at(104)
  let k = "sd_repeat_bits(\{s})"
  let b = "(b : Num)"
  let need = word("word(\{k})")
  let env = sd_header_span_env(b) +
    [(sd_state, "(view : \{bs})"), ("(p : Num)", b), (word("need"), need)]
  let limit = @bool.conjunct1(at("sd_repeat_limit", [s]))
  let positive = sd_apply(@bool.conjunct2(at("sd_repeat_limit", [s])), facts)
  let part = facts
    .filter(t => @logic.head_name(@kernel.concl(t)) == "sd_field_prefix")
    .last()
    .unwrap()
  let need_more = sd_arithmetic(
    [positive, sd_unfold("sd_field_prefix", part)[2]],
    tm("\{sd_rle_at(68)} < \{k}"),
  )
  let size = sd_apply(at("sd_val_word", [k]), [], solve=g => {
    sd_arithmetic([limit], g)
  })
  let law = @simp.pure_rewrite_rule(ths([size]))(
    sd_instance("sd_field_span", env),
  )
  let read = sd_apply(law, facts, solve=g => sd_arithmetic([limit], g))
  sd_rle_extra_select(8, s, b, facts + [need_more], read, [])
}

///|
fn sd_header_repeat_point() -> Unit raise {
  sd_header_point_rule(8, facts => sd_rle_start(8, facts, sd_rle_saved_select))
}

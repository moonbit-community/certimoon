// Couple the helper's word arithmetic to one read_run. No part of
// the old run or its suffix is borrowed until its size is bounded.

///|
fn sd_run_fill_value(expr : String) -> String {
  expr.replace_all(old=sd_prior, new=sd_run_prior_bytes())
}

///|
fn sd_run_plan_finish(
  path : Int32,
  cases : Array[@kernel.Term],
  data : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let vars = sd_run_plan_vars()
  let old = path == 0
  let built = path >= 2
  let fill = sd_run_fill_value(sd_run_output)
  let num = "val(\{sd_run_count})"
  let width = "val(\{sd_run_fill_value(sd_run_byte)})"
  let values = vars + [num, width]
  values[3] = if old { sd_old_run } else { fill }
  values[8] = if old { word("i") } else { sd_run_end }
  values[9] = word(
    if path == 1 {
      "word(7)"
    } else if path == 3 {
      "word(8)"
    } else {
      "word(11)"
    },
  )
  if !built {
    for i in 4..<8 {
      values[i] = if i < 6 { "(NIL : \{bs})" } else { "(NIL : \{sd_ns})" }
    }
  }
  let nums = sd_numbers(data)
  let addr = [
    sd_apply(at("sd_run_address", [word("p"), word("i")]), data, solve=g => {
      sd_arithmetic(nums, g)
    }),
    sd_apply(at("sd_run_address", [word("p"), word("nl")]), data, solve=g => {
      sd_arithmetic(nums, g)
    }),
    @bool.mp(at("sd_parse_addresses", [word("p")]), data[0]),
  ]
  let tests = [sd_run_over, sd_run_more].mapi((i, x) => {
    let zero = if i == 0 { !old } else { path != 1 }
    let cmp = data.filter(t => {
      @basics.is_eq(@kernel.concl(t)) &&
      @logic.head_name(@equal.lhs(@kernel.concl(t))) ==
      (if i == 0 { "word_igt" } else { "word_ilt" })
    })
    sd_under(
      tm((if zero { "" } else { "!" }) + "(\{x} == word(0))"),
      nums,
      seq([rw([thm("wasm_bool_zero")] + cmp), @int.asm_arith_tac]),
    )
  })
  let flag = if !built {
    []
  } else {
    let eq = sd_fill(
      tm(
        "(\{sd_table_good}) == (valid_litlen_tree(\{sd_ll}) && valid_distance_tree(\{sd_dd}))",
      ),
      data,
      g => raise Failure(@logic.show(g)),
    )
    let pass = sd_fill(
      tm(
        (if path == 2 { "!" } else { "" }) +
        "(valid_litlen_tree(\{sd_ll}) && valid_distance_tree(\{sd_dd}))",
      ),
      data,
      g => raise Failure(@logic.show(g)),
    )
    [
      @kernel.eq_mp(
        @equal.sym(
          if path == 2 {
            @equal.ap_term(@kernel.rator(@kernel.concl(pass)), eq)
          } else {
            eq
          },
        ),
        pass,
      ),
    ]
  }
  let status = if !built {
    []
  } else {
    [
      sd_under(
        tm(
          (if path == 3 { "!" } else { "" }) +
          "(wasm_bool(\{sd_table_good}) == word(0))",
        ),
        [],
        seq([
          rw(flag),
          @tactics.conv_tac(@words.word_reduce_conv),
          rw([thm("wasm_bool_zero")]),
        ]),
      ),
    ]
  }
  let math = (g : @kernel.Term) => {
    sd_under(
      g,
      nums,
      seq([
        rw(
          addr +
          [
            @lists.thm("LENGTH_APPEND"),
            @lists.thm("LENGTH"),
            @lists.thm("LENGTH_REPLICATE"),
          ],
        ),
        @int.asm_arith_tac,
      ]),
    )
  }
  let prove = (g : @kernel.Term) => {
    let key = @logic.head_name(g)
    if key == "sd_repeat_memory" {
      return sd_under(
        g,
        [],
        seq([
          rw([thm("sd_repeat_memory")] + tests),
          h => {
            let t = sd_fill(h.1, data, q => {
              if @basics.is_eq(q) && @logic.head_name(@equal.lhs(q)) == "APPEND" {
                let join = data.filter(t => {
                  @basics.is_eq(@kernel.concl(t)) &&
                  @logic.head_name(@equal.lhs(@kernel.concl(t))) == "APPEND"
                })
                return sd_under(
                  q,
                  [],
                  rw([@equal.gsym(@lists.thm("APPEND_ASSOC"))] + join),
                )
              }
              math(q)
            })
            @tactics.accept_tac(t)(h)
          },
        ]),
      )
    }
    if @basics.is_forall(g) {
      return sd_under(
        g,
        [],
        seq([gen, rw([thm("sd_run_result_mem"), @class.thm("ETA_AX")] + tests)]),
      )
    }
    if @basics.is_eq(g) && @logic.head_name(@equal.lhs(g)) == "sd_run_response" {
      return sd_under(g, [], rw([thm("sd_run_response")] + tests + status))
    }
    sd_under(
      g,
      [],
      seq([
        @tactics.try_tac(
          @logic.solve(
            seq([@tactics.conv_tac(@words.word_reduce_conv), rw([])]),
          ),
        ),
        h => @tactics.accept_tac(math(h.1))(h),
      ]),
    )
  }
  let proof = sd_under(
    cases[path],
    [],
    seq([
      sd_witness(values),
      g => @tactics.accept_tac(sd_fill(g.1, data + flag, prove))(g),
    ]),
  )
  sd_run_pick(cases, path, proof)
}

///|
fn sd_run_plan_write(
  cases : Array[@kernel.Term],
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let pre = sd_run_plan_vars()[0]
  let tail = sd_run_plan_vars()[2]
  let num = "val(\{sd_run_count})"
  let width = "val(\{sd_run_fill_value(sd_run_byte)})"
  let fill = sd_run_fill_value(sd_run_output)
  let lens = "(lens : \{sd_ns})"
  let lengths = "REPLICATE(\{num},\{width})"
  let sum = "APPEND(\{lens},\{lengths})"
  let raw = "APPEND(\{pre},\{fill})"
  let total = "val(\{word("nl")})+val(\{word("nd")})"
  let nums = sd_numbers(facts)
  let solve = (g : @kernel.Term) => sd_arithmetic(nums, g)
  let written = sd_apply(
    at("sd_run_width_fill", [sd_run_fill_value(sd_run_byte), num]),
    facts,
  )
  let filled = sd_apply(
    at("sd_widths_append", [pre, fill, lens, lengths]),
    facts + [written],
    solve~,
  )
  let lengths_ = sd_under(
    tm(
      "LENGTH(\{raw}) == LENGTH(\{sum}) && LENGTH(\{sum}) == val(\{word("i")})+\{num}",
    ),
    nums,
    seq([
      rw([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH_REPLICATE")]),
      @int.asm_arith_tac,
    ]),
  )
  let eq = sd_apply(
    at("sd_run_width_head", [raw, tail, sum]),
    sd_fields(lengths_),
  )
  let stage = @simp.pure_rewrite_rule(
    ths([@equal.gsym(@lists.thm("APPEND_ASSOC"))]),
  )(@kernel.eq_mp(@equal.sym(eq), filled))
  let small = sd_apply(at("sd_widths_repeat", [num, width]), facts)
  let all = sd_under(
    tm("ALL((w : Num) => w <= 15,\{sum})"),
    [],
    rw([@lists.thm("ALL_APPEND"), small, facts[11]]),
  )
  let data = facts + sd_fields(lengths_) + [filled, stage, all]
  sd_decide(tm("val(\{word("i")})+\{num} < \{total}"), (more, test_) => {
    if more {
      return sd_run_plan_finish(1, cases, data + [test_])
    }
    let full = sd_arithmetic(
      nums + [test_],
      tm("val(\{word("i")})+\{num} == \{total}"),
    )
    let rule = sd_instance("sd_run_tables", [
      ("(raw : \{bs})", raw),
      (lens, sum),
    ])
    let tab = sd_apply(rule, data, solve=g => {
      sd_arithmetic(sd_numbers(data) + [full], g)
    })
    sd_recover(tab, t => {
      sd_decide(
        tm("valid_litlen_tree(\{sd_ll}) && valid_distance_tree(\{sd_dd})"),
        (ok, passed) => {
          sd_run_plan_finish(
            if ok {
              3
            } else {
              2
            },
            cases,
            data + sd_flat(t) + [full, passed],
          )
        },
      )
    })
  })
}

///|
fn sd_run_plan() -> Unit raise {
  let cases = Array::makei(4, sd_run_plan_case)
  let pre = tm(sd_run_plan_input())
  let f = sd_fields(@kernel.assume_rule(pre))
  let n = "val(\{sd_run_count})"
  let i = "val(\{word("i")})"
  let total = "val(\{word("nl")})+val(\{word("nd")})"
  let a = word("extra")
  let sym = "val(\{word("sym")})"
  let bits = "sd_repeat_bits(\{sym})"
  let lens = "(lens : \{sd_ns})"
  let b = "(b : Num)"
  let raw = "(buf : \{bs})"
  let vars = sd_run_plan_vars()
  let bound = sd_under(
    tm("EXP(2,\{bits}) <= 128"),
    [@bool.conjunct1(at("sd_repeat_limit", [sym]))],
    seq([
      rw([arith("128 == EXP(2,7)"), @arith.thm("LE_EXP")]),
      @int.asm_arith_tac,
    ]),
  )
  let small = sd_arithmetic(
    [f[16], bound, at("le_bits_bound", [bits, "(c : \{bs})", b])],
    tm("val(\{a}) < 128"),
  )
  let size = sd_fields(@bool.mp(at("sd_repeat_size", [word("sym"), a]), small))
  let digits = sd_fields(
    sd_apply(
      sd_instance("sd_run_arithmetic", [(word("num"), sd_run_count)]),
      f + size,
    ),
  )
  let proof = sd_decide(tm("\{total} < \{i}+\{n}"), (over, test_) => {
    let cmp = if over {
      test_
    } else {
      sd_arithmetic([test_], tm("\{i}+\{n} <= \{total}"))
    }
    let k = if over { "0" } else { n }
    let split = sd_apply(at("sd_run_buffer_split", [raw, i, k]), [], solve=g => {
      sd_arithmetic(sd_numbers(f) + [cmp], g)
    })
    sd_recover(split, t => {
      let parts_ = sd_fields(t)
      let nums = sd_numbers(f + size + digits + parts_ + [cmp])
      let head = sd_apply(
        at("sd_run_width_head", [
          vars[0],
          "APPEND(\{sd_old_run},\{vars[2]})",
          lens,
        ]),
        [],
        solve=g => sd_arithmetic(nums, g),
      )
      let widths = @kernel.eq_mp(head, @equal.subs(ths([parts_[2]]), f[9]))
      let prev = sd_run_fill_value(sd_run_last)
      let cond = tm("\{sym} == 16")
      let neq = @bool.mp(f[17], @kernel.assume_rule(cond))
      let last = sd_apply(
        at("sd_run_previous", [i, vars[0], sd_padding, lens]),
        f + [widths, neq],
      )
      let repeat_ = @bool.disch(cond, @bool.conj(neq, last))
      let decoded = sd_fields(
        sd_apply(
          sd_instance("sd_run_decode", [(word("priorval"), prev)]),
          f + [repeat_],
        ),
      )
      let buf = sd_under(
        tm("LENGTH(\{vars[0]})+LENGTH(\{sd_old_run})+LENGTH(\{vars[2]}) == 320"),
        [],
        seq([
          @tactics.mp_tac(f[8]),
          rw([parts_[2], @lists.thm("LENGTH_APPEND")]),
          @int.arith_tac,
        ]),
      )
      let data = f + size + digits + parts_ + [cmp, widths, buf] + decoded
      if over {
        sd_run_plan_finish(0, cases, data)
      } else {
        sd_run_plan_write(cases, data)
      }
    })
  })
  let final_ = @bool.gen_all(@bool.disch(pre, proof))
  sd_closed("sd_run_plan", @kernel.concl(final_), final_)
}

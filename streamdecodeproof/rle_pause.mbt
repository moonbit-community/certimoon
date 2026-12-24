// A failed search and repeat-previous at index zero both denote the
// zero run in the specification. A short read instead retains its exact
// code or extra-field prefix and still requires another bit.

///|
fn sd_rle_zero_run() -> String {
  let input = "APPEND(\{sd_token_slice()},(z : \{bs}))"
  "(∀ z : \{bs}, read_run(\{input},(lens : \{sd_ns}),decode_symbol(\{input},(a : Num),\{sd_rle_tree()},7)) == (0,0,0))"
}

///|
fn sd_rle_pause_case(path : String) -> String {
  let s = "val(\{word("sym")})"
  let c = sd_token_slice()
  let g = "val(\{word("g")})"
  let a = word("saved")
  let q = "(q : Num)"
  let b = "(b : Num)"
  let p = "(a : Num)"
  let tree = sd_rle_tree()
  let short = "\{word("w")} == word(0) && \{word("n")} == \{word("u")}"
  if path == "bad" {
    return sd_rle_zero_run()
  }
  if path == "code" {
    return "\{short} && \{q} == \{p}+\{g} && \{g} < sd_search_limit(\{tree},7) && val(\{a}) == fixed_prefix(\{g},\{c},\{p}) && dec_misses(\{g},\{c},\{p},\{tree})"
  }
  "\{short} && \{q} == \{b}+\{g} && \{g} < sd_repeat_bits(\{s}) && val(\{a}) == le_bits(\{c},\{b},\{g}) && " +
  "decode_symbol(\{c},\{p},\{tree},7) == (\{s},\{b}) && 0 < \{b} && 16 <= \{s} && \{s} < 19 && (\{s} == 16 → !(\{sd_rle_at(100)} == 0))"
}

///|
fn sd_rle_pause(path : String) -> Unit raise {
  let pre = @kernel.vsubst(
    @list.List([(tm(word("a")), tm(word("saved")))]),
    tm("\{sd_rle_history()} && \{sd_rle_pause_case(path)}"),
  )
  let f = sd_rle_context(sd_fields(@kernel.assume_rule(pre)))
  let next = "(next : \{bs})"
  let pos = "(q : Num)"
  let g = "val(\{word("g")})"
  let c = sd_token_slice()
  let bad = path == "bad"
  let rc = word(if bad { "word(11)" } else { "word(0)" })
  let more = if bad {
    []
  } else {
    let zero = sd_under(
      tm("val(\{word("w")}) == 0"),
      [],
      rw([f[22], @words.thm("VAL_WORD_0")]),
    )
    if path == "code" {
      [
        zero,
        sd_apply(at("sd_limit_bound", [sd_rle_tree(), "7"]), [], solve=j => {
          sd_arithmetic([], j)
        }),
        at("sd_prefix_bound", [g, c, "(a : Num)"]),
      ]
    } else {
      let s = "val(\{word("sym")})"
      let repeat_ = @bool.conjunct1(at("sd_repeat_limit", [s]))
      let range = sd_arithmetic(sd_numbers(f) + [repeat_], tm("\{g} <= 7"))
      let cases = sd_arithmetic(
        f[29:32].to_owned(),
        tm(
          "\{s} == 0 || \{s} == 16 && !(\{sd_rle_at(100)} == 0) || \{s} == 17 || \{s} == 18",
        ),
      )
      [zero, repeat_, range, at("le_bits_bound", [g, c, "(b : Num)"]), cases]
    }
  }
  let data = f + more
  let regs = sd_rle_args(path, rc)
  let image = sd_header_image_facts(regs, data, !bad)
  let facts = data + image
  let need = @kernel.vsubst(
    @list.List([(tm(rc), tm(word("rc")))]),
    sd_rle_next_need(path, false),
  )
  let slices = sd_fields(@kernel.assume_rule(need))
  let advance = if bad {
    let command = sd_rle_reject_command(facts, f[22], "0", "0", "0")
    let priority = sd_under(
      tm(
        "sd_priority(sd_at(\{next},12),sd_at(\{next},108)) < sd_priority(\{sd_rle_at(12)},\{sd_rle_at(108)})",
      ),
      [],
      seq([
        rw([thm("sd_priority"), f[6]] + image),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        rw([]),
      ]),
    )
    sd_header_finish(pos, path, "reject", facts + [command, priority])
  } else {
    let prefix_ = sd_rle_prefix_next(path, facts, slices)
    let support = sd_header_continue(7, pos, facts + [prefix_])
    sd_header_finish(pos, "wait", "saved", facts + support)
  }
  let result = @bool.gen_all(
    @bool.disch(
      pre,
      @bool.gen(
        tm(next),
        @bool.disch(need, @bool.prove_hyp(slices[0], advance)),
      ),
    ),
  )
  sd_closed("sd_rle_pause_" + path, @kernel.concl(result), result)
}

///|
fn sd_rle_pauses() -> Unit raise {
  for path in ["bad", "code", "extra"] {
    sd_rle_pause(path) catch {
      e => raise Failure("pause " + path + " " + e.to_string())
    }
  }
}

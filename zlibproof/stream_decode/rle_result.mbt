// A symbol can require an extra field in this same pass. Reduce that
// arm to the saved-symbol helper with its new reservoir and empty code.

///|
fn sd_rle_search() -> String {
  sd_hgoal
  .replace_all(old="(rows : \{bs})", new=sd_cl_rows)
  .replace_all(old=word("cap"), new=word("word(19)"))
}

///|
fn sd_rle_entry(sym : String, extra : String) -> String {
  let ws = sd_rle_regs("run")
  let frame = sd_rle_frame(ws)
  let args = sd_rle_state_args(sym, extra, frame)
  let status = sd_run_bind(sd_run_response_call(), sym, extra)
  let limits = sd_run_bind(sd_run_limits, sym, extra)
  "(\{limits},\{word(status)},sd_run_result_mem(\{args.join(",")}))"
}

///|
fn sd_rle_plain(path : String) -> String {
  let rc = if path == "bad" { "word(11)" } else { "word(0)" }
  "(true,\{word(rc)},\{region(sd_hdr_cells(7,sd_rle_regs(path)))})"
}

///|
fn sd_rle_repeat_subst() -> Array[(String, String)] {
  let fields = ["u", "r", "w", "word(0)", "word(0)", "word(0)", "word(0)"]
  sd_hdr_words[:7].to_owned().mapi((i, name) => (word(name), word(fields[i]))) +
  [(word("repeat0"), word("sym"))]
}

///|
fn sd_rle_word_flags() -> Unit raise {
  let s = word("sym")
  let _ = lemma(
    "sd_rle_word_flags",
    "∀ sym : Word[32], ∀ i : Word[32], val(sym) < 19 → " +
    "!(sym == word(4294967295)) && !word_ilt(sym,word(0)) && !word_igt(sym,word(18)) && " +
    "(word_ilt(sym,word(16)) == (val(sym) < 16)) && ((sym == word(16)) == (val(sym) == 16)) && ((i == word(0)) == (val(i) == 0))",
    seq([
      gen,
      @tactics.disch_tac,
      sd_fact("sd_token_small", [s], @int.asm_arith_tac),
      arw([
        @words.thm("WORD_ILT"),
        @words.thm("WORD_IGT"),
        @equal.gsym(@words.thm("VAL_EQ")),
      ]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_rle_symbol_result(path : String) -> Unit raise {
  let sym = word("sym")
  let tag = if path == "code" {
    word(sd_hshort)
  } else if path == "invalid" {
    word(sd_hbad)
  } else {
    sym
  }
  let tuple = "((" +
    (["u", "r", "w", "a", "g"].map(word) + [tag]).join(",") +
    "))"
  let s = "val(\{sym})"
  let i = "val(\{word("i")})"
  let sent = path == "invalid" || path == "code"
  let test_ = if sent {
    "true"
  } else {
    "\{s} < 19 && " +
    (if path == "zero" {
      "\{s} == 16 && \{i} == 0"
    } else if path == "literal" {
      "\{s} < 16"
    } else {
      "16 <= \{s} && (\{s} == 16 → !(\{i} == 0))"
    })
  }
  let pre = tm(
    "\{sd_rle_search()} == \{tuple} && \{word("acc0")} == word(0) && \{word("got0")} == word(0) && \{word("repeat0")} == word(0) && \{test_}",
  )
  let f = sd_fields(@kernel.assume_rule(pre))
  let rules = [
    @pair.thm("FST"),
    @pair.thm("SND"),
    thm("wasm_bool_zero"),
    @words.thm("WORD_OR_EQ_0"),
  ]
  let start = @bool.spec_all(thm("sd_header_symbol_result"))
  let raw = @kernel.trans(
    start,
    @simp.rewrite_conv(ths(f[:4].to_owned() + rules))(
      @equal.rhs(@kernel.concl(start)),
    ),
  )
  let head = @equal.lhs(@kernel.concl(raw))
  let result = match path {
    "repeat" =>
      @kernel.vsubst(
        @list.List(sd_rle_repeat_subst().map(x => (tm(x.1), tm(x.0)))),
        tm(sd_hdr_output(8)),
      )
    "literal" => tm(sd_rle_entry("sym", "word(0)"))
    "code" => tm(sd_rle_plain("code"))
    _ => tm(sd_rle_plain("bad"))
  }
  let flags = if sent {
    []
  } else {
    sd_fields(@bool.mp(at("sd_rle_word_flags", [sym, word("i")]), f[4]))
  }
  let more = if path == "repeat" {
    [sd_arithmetic(f[4:].to_owned(), tm("!(\{s} < 16)"))]
  } else if path == "literal" {
    [sd_arithmetic(f[4:].to_owned(), tm("!(\{s} == 16)"))]
  } else {
    []
  }
  let check = if path == "literal" || path == "repeat" {
    [
      sd_under(
        tm(
          "!((if !(\{s} == 16) { \{word("word(1)")} } else { \{word("i")} }) == word(0))",
        ),
        f[4:].to_owned(),
        seq([
          @class.cond_cases_tac,
          rw([
            @equal.gsym(@words.thm("VAL_EQ")),
            @words.thm("VAL_WORD_1"),
            @words.thm("VAL_WORD_0"),
          ]),
          @int.asm_arith_tac,
        ]),
      ),
    ]
  } else {
    []
  }
  let rhs = if path == "repeat" {
    [
      @simp.rewrite_rule(ths(rules))(
        sd_instance("sd_header_repeat_result", sd_rle_repeat_subst()),
      ),
    ]
  } else {
    []
  }
  let proof = sd_under(
    @basics.mk_eq(head, result),
    f[4:].to_owned(),
    seq([
      rw([raw] + rhs),
      rw(rules + flags),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw(rules + flags + more + check + f[4:].to_owned()),
      rw(check),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
      @tactics.repeat_tac(
        seq([
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          arw([]),
        ]),
      ),
    ]),
  )
  let checked = @bool.gen_all(@bool.disch(pre, proof))
  sd_closed("sd_rle_symbol_" + path, @kernel.concl(checked), checked)
}

///|
fn sd_rle_symbol_cases() -> Unit raise {
  for path in ["code", "invalid", "zero", "literal", "repeat"] {
    sd_rle_symbol_result(path) catch {
      e => raise Failure("symbol " + path + " " + e.to_string())
    }
  }
}

///|
fn sd_rle_need() -> String {
  "sd_repeat_bits(val(\{word("sym")}))"
}

///|
fn sd_rle_extra_read() -> String {
  let k = sd_rle_need()
  "sd_fread(\{k},\{word("word(\{k})")},\{word("len")},(input : \{bs}),\{sd_finitial.map(word).join(",")})"
}

///|
fn sd_rle_need_word() -> String {
  let s = word("sym")
  "(if !(sym == word(16)) { if !(\{s} == word(17)) { \{word("word(7)")} } else { word(3) } } else { word(2) })"
}

///|
fn sd_repeat_read_size() -> Unit raise {
  let s = word("sym")
  let k = sd_rle_need()
  let raw = sd_rle_need_word()
  let _ = lemma(
    "sd_repeat_read_size",
    "∀ sym : Word[32], 16 <= val(sym) → \{raw} == word(\{k}) && val((word(\{k}) : Word[32])) == \{k}",
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.conj_tac,
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              @tactics.match_mp_tac(thm("sd_val_word")),
              @tactics.mp_tac(at("sd_repeat_limit", ["val(\{s})"])),
              @int.arith_tac,
            ]),
          ),
          seq([
            rw([thm("sd_repeat_bits"), @equal.gsym(@words.thm("VAL_EQ"))]),
            @tactics.conv_tac(@words.word_reduce_conv),
            @tactics.repeat_tac(@class.cond_cases_tac),
            @tactics.conv_tac(@words.word_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn sd_rle_extra_result(wait : Bool) -> Unit raise {
  let k = sd_rle_need()
  let size = word("word(\{k})")
  let sym = word("sym")
  let a = word("a")
  let g = word("g")
  let regs = ["u", "r", "w", "a", "g"].map(word).join(",")
  let side = if wait {
    "val(\{g}) < \{k}"
  } else {
    "val(\{g}) == \{k} && val(\{a}) < 2147483648"
  }
  let pre = tm(
    "\{sd_rle_extra_read()} == (\{regs}) && 16 <= val(\{sym}) && \{word("code0")} == word(0) && \{word("depth0")} == word(0) && \{side}",
  )
  let f = sd_fields(@kernel.assume_rule(pre))
  let sizes = sd_fields(@bool.mp(at("sd_repeat_read_size", [sym]), f[1]))
  let test_ = sd_under(
    tm((if wait { "" } else { "!" }) + "(word_ugt(\{size},\{g}))"),
    sd_numbers(f),
    seq([rw([thm("val_ugt"), sizes[1]]), @int.asm_arith_tac]),
  )
  let flag = if wait {
    []
  } else {
    [
      sd_under(
        tm("!word_ilt(\{a},word(0))"),
        [],
        seq([
          rw([@words.thm("WORD_ILT"), @bool.mp(at("sd_token_small", [a]), f[5])]),
          @tactics.conv_tac(@words.word_reduce_conv),
          @int.arith_tac,
        ]),
      ),
    ]
  }
  let raw = sd_instance("sd_header_repeat_result", [(word("repeat0"), sym)])
  let result = tm(
    if wait {
      sd_rle_plain("extra")
    } else {
      sd_rle_entry("sym", "a")
    },
  )
  let eq = @basics.mk_eq(@equal.lhs(@kernel.concl(raw)), result)
  let proof = sd_under(
    eq,
    [],
    seq([
      rw([raw]),
      rw([thm("wasm_bool_zero")]),
      rw(
        sizes +
        flag +
        [test_, @pair.thm("FST"), @pair.thm("SND")] +
        f[:4].to_owned(),
      ),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  let checked = @bool.gen_all(@bool.disch(pre, proof))
  sd_closed(
    if wait {
      "sd_rle_extra_wait"
    } else {
      "sd_rle_extra_done"
    },
    @kernel.concl(checked),
    checked,
  )
}

///|
fn sd_rle_extra_cases() -> Unit raise {
  for wait in [true, false] {
    sd_rle_extra_result(wait)
  }
}

// Reduce the exact postcondition of the native token helper at a
// reader return. The table witnesses cover all legal length/distance
// symbols. Reserved codes and the two reader sentinels stay distinct.

///|
fn sd_token_small() -> Unit raise {
  let w = word("v")
  let _ = lemma(
    "sd_token_small",
    "∀ v : Word[32], val(v) < 2147483648 → ival(v) == int_of_num(val(v))",
    seq([
      gen,
      @tactics.mp_tac(@bool.ispec(tm(w), @words.thm("IVAL_EQ_VAL"))),
      rw([@words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @int.arith_tac,
    ]),
  )
}

///|
fn sd_tok_read(sub : Int32) -> String {
  if sub == 0 || sub == 3 {
    sd_hgoal
    .replace_all(
      old="(rows : \{bs})",
      new=if sub == 0 { sd_lrows } else { sd_drows },
    )
    .replace_all(
      old=word("cap"),
      new=word(if sub == 0 { "word(288)" } else { "word(32)" }),
    )
  } else {
    sd_fread_target.replace_all(old=word("need"), new=word("extra0"))
  }
}

///|
fn sd_token_outcome(sub : Int32, path : String) -> (Array[String], String) {
  let ws = sd_tok_initial.copy()
  for
    i, k in [
      0,
      1,
      2,
      if sub == 0 || sub == 3 {
        5
      } else {
        3
      },
      if sub == 0 || sub == 3 {
        6
      } else {
        4
      },
    ] {
    ws[k] = if i < 3 || path == "wait" {
      word(["u", "r", "w", "a", "g"][i])
    } else {
      word("word(0)")
    }
  }
  let sum = word("word_add(\{word("base0")},\{word("a")})")
  let rc = match path {
    "wait" => "word(0)"
    "invalid" | "reserved" | "far" => "word(11)"
    "end" => "if \{word("last")} == word(1) { word(10) } else { word(2) }"
    "literal" => {
      ws[11] = word("word(1)")
      ws[12] = word("word((sym : Num))")
      "word(8)"
    }
    "length" | "distance" => {
      let tag = if path == "length" { "len" } else { "dist" }
      ws[11] = word(if path == "length" { "word(2)" } else { "word(4)" })
      ws[12] = word("word(EL((idx : Num),\{tag}_base))")
      ws[13] = word("word(EL((idx : Num),\{tag}_extra))")
      "word(8)"
    }
    "count" => {
      ws[9] = sum
      ws[11] = word("word(3)")
      "word(8)"
    }
    _ => {
      ws[10] = sum
      ws[11] = word("word(0)")
      "word(9)"
    }
  }
  (ws, word(rc))
}

///|
fn sd_token_equation(sub : Int32, path : String) -> Unit raise {
  let idx = "(idx : Num)"
  let sym = "(sym : Num)"
  let sum = word("word_add(\{word("base0")},\{word("a")})")
  let huff = sub == 0 || sub == 3
  let five = ["u", "r", "w", "a", "g"].map(word)
  let tag = match path {
    "wait" => sd_hshort
    "invalid" => sd_hbad
    "end" => "word(256)"
    "length" => "word(257+\{idx})"
    "distance" => "word(\{idx})"
    _ => "word(\{sym})"
  }
  let tuple = "(" +
    (if huff { five + [word(tag)] } else { five }).join(",") +
    ")"
  let test_ = if huff {
    match path {
      "reserved" =>
        if sub == 0 {
          "285 < \{sym} && sym < 288"
        } else {
          "30 <= \{sym} && sym < 32"
        }
      "length" => "\{idx} < 29"
      "distance" => "\{idx} < 30"
      "literal" => "\{sym} < 256"
      _ => "true"
    }
  } else if path == "wait" {
    "val(\{word("g")}) < val(\{word("extra0")})"
  } else {
    "\{word("g")} == \{word("extra0")} && val(\{word("a")}) < 2147483648 && " +
    (if sub == 2 {
      "3 <= val(\{sum}) && val(\{sum}) <= 258"
    } else {
      "1 <= val(\{sum}) && val(\{sum}) <= 32768 && val(\{word("hist0")}) <= 32768 && val(\{word("win0")}) <= 32768 && " +
      (if path == "far" {
        "(val(hist0) < val(\{sum}) || val(win0) < val(\{sum}))"
      } else {
        "val(\{sum}) <= val(hist0) && val(\{sum}) <= val(win0)"
      })
    })
  }
  let pre = tm(
    "\{sd_tok_read(sub)} == \{tuple} && val(\{word("sub")}) == \{sub} && \{test_}",
  )
  let (ws, rc) = sd_token_outcome(sub, path)
  let goal = tm("\{sd_tok_output} == (\{rc},\{region(sd_tok_cells(ws))})")
  let facts = sd_fields(@kernel.assume_rule(pre))
  let nums = facts[1:].to_owned()
  let small = (v : String) => {
    sd_apply(at("sd_token_small", [v]), nums, solve=g => sd_arithmetic(nums, g))
  }
  let scalar = if huff &&
    (
      path == "length" ||
      path == "literal" ||
      path == "reserved" ||
      path == "distance"
    ) {
    let n = if path == "length" {
      "257+\{idx}"
    } else if path == "distance" {
      idx
    } else {
      sym
    }
    [
      sd_apply(at("sd_val_word", [n]), nums, solve=g => sd_arithmetic(nums, g)),
      sd_apply(at("sd_ival_word", [n]), nums, solve=g => sd_arithmetic(nums, g)),
    ]
  } else if !huff && path != "wait" {
    [small(word("a")), small(sum)] +
    (if sub == 2 { [] } else { [small(word("hist0")), small(word("win0"))] })
  } else {
    []
  }
  let rt = [
    @pair.thm("FST"),
    @pair.thm("SND"),
    thm("wasm_bool_zero"),
    @words.thm("WORD_OR_EQ_0"),
  ]
  let simplify = @simp.rewrite_rule(ths([facts[0]] + rt))
  let raw = simplify(@bool.spec_all(thm("sd_token_result")))
  let laws = if path == "length" || path == "distance" {
    let name = "sd_token_" + path
    let eq = sd_apply(at(name + "_correct", [idx]), nums)
    let pair = @simp.pure_once_rewrite_rule(ths([thm(name)]))(eq)
    ["FST", "SND"].map(t => {
      let get = @kernel.rator(tm("\{t}((\{word("g")},\{word("r")}))"))
      simplify(@equal.ap_term(get, pair))
    })
  } else {
    []
  }
  let normalized = @simp.pure_rewrite_rule(ths(laws))(raw)
  let subeq = sd_under(
    tm("\{word("sub")} == word(\{sub})"),
    nums,
    seq([
      rw([@equal.gsym(@words.thm("VAL_EQ"))]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @int.asm_arith_tac,
    ]),
  )
  let flag = if huff {
    []
  } else {
    let cmp = "word_ugt(\{word("extra0")},\{word("g")})"
    let check = if path == "wait" { cmp } else { "!(\{cmp})" }
    [
      sd_under(
        tm(check),
        nums,
        seq([arw([thm("val_ugt")]), @int.asm_arith_tac]),
      ),
    ]
  }
  let positive = if path == "match" || path == "far" {
    [
      sd_under(
        tm("!word_ile(\{sum},word(0))"),
        nums,
        seq([
          rw([@words.thm("WORD_ILE")] + scalar),
          @tactics.conv_tac(@words.word_reduce_conv),
          @int.asm_arith_tac,
        ]),
      ),
    ]
  } else {
    []
  }
  let fix = [subeq] +
    scalar +
    [
      thm("val_ugt"),
      @words.thm("WORD_ILT"),
      @words.thm("WORD_ILE"),
      @words.thm("WORD_IGE"),
      @words.thm("WORD_IGT"),
      @equal.gsym(@words.thm("VAL_EQ")),
    ]
  let proof = sd_under(
    goal,
    nums,
    seq([
      rw([normalized]),
      rw(flag + positive + [thm("wasm_bool_zero")]),
      rw(fix),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw(
        scalar +
        ["INT_OF_NUM_LT", "INT_OF_NUM_LE", "INT_OF_NUM_GT", "INT_OF_NUM_GE"].map(
          @int.thm,
        ),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.conv_tac(@int.int_reduce_conv),
      rw([]),
      @tactics.repeat_tac(
        seq([
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          @tactics.try_tac(
            @logic.solve(
              @tactics.first_x_assum(u => {
                seq([
                  @tactics.mp_tac(u),
                  @class.cond_cases_tac,
                  @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
                  rw([
                    @wasm.thm("wasm_bool"),
                    @words.thm("VAL_WORD_0"),
                    @words.thm("VAL_WORD_1"),
                  ]),
                  @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
                  @class.cond_cases_tac,
                  @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
                  rw([@words.thm("VAL_WORD_0"), @words.thm("VAL_WORD_1")]),
                  @int.asm_arith_tac,
                ])
              }),
            ),
          ),
          rw([]),
        ]),
      ),
    ]),
  )
  let result = @bool.gen_all(@bool.disch(pre, proof))
  assert_true(@kernel.hyp(result).is_empty())
  @logic.record("sd_token_result_\{sub}_\{path}", result, kind="theorem")
}

///|
fn sd_token_wait_ll() -> Unit raise {
  sd_token_equation(0, "wait")
}

///|
fn sd_token_invalid_ll() -> Unit raise {
  sd_token_equation(0, "invalid")
}

///|
fn sd_token_reserved_ll() -> Unit raise {
  sd_token_equation(0, "reserved")
}

///|
fn sd_token_end_ll() -> Unit raise {
  sd_token_equation(0, "end")
}

///|
fn sd_token_literal_ll() -> Unit raise {
  sd_token_equation(0, "literal")
}

///|
fn sd_token_length_ll() -> Unit raise {
  sd_token_equation(0, "length")
}

///|
fn sd_token_wait_3() -> Unit raise {
  sd_token_equation(3, "wait")
}

///|
fn sd_token_invalid_3() -> Unit raise {
  sd_token_equation(3, "invalid")
}

///|
fn sd_token_reserved_3() -> Unit raise {
  sd_token_equation(3, "reserved")
}

///|
fn sd_token_distance_3() -> Unit raise {
  sd_token_equation(3, "distance")
}

///|
fn sd_token_wait_2() -> Unit raise {
  sd_token_equation(2, "wait")
}

///|
fn sd_token_wait_4() -> Unit raise {
  sd_token_equation(4, "wait")
}

///|
fn sd_token_count_2() -> Unit raise {
  sd_token_equation(2, "count")
}

///|
fn sd_token_match_4() -> Unit raise {
  sd_token_equation(4, "match")
}

///|
fn sd_token_far_4() -> Unit raise {
  sd_token_equation(4, "far")
}

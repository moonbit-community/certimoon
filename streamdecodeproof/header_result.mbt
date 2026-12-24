// Reduce only the reader at the front of the native helper. The
// remaining comparisons are on the returned field and the old cells.

///|
fn sd_header_env() -> Array[(String, String)] {
  sd_hdr_words.mapi((i, name) => {
    (word(name), word("word(sd_at((view : \{bs}),\{sd_hdr_offsets[i]}))"))
  }) +
  [
    (word("off"), word("i")),
    (word("len"), word("n")),
    ("(input : \{bs})", "(chunk : \{bs})"),
  ]
}

///|
fn sd_hdr_field_read(mode : Int32) -> String {
  sd_fread_target.replace_all(
    old=word("need"),
    new=word("word(\{sd_header_width(mode)})"),
  )
}

///|
fn sd_header_field_reduce(mode : Int32, wait : Bool) -> Unit raise {
  let w = sd_header_width(mode)
  let need = word("word(\{w})")
  let a = word("a")
  let g = word("g")
  let tuple = ["u", "r", "w", "a", "g"].map(word).join(",")
  let cond = if wait {
    "val(\{g}) < \{w}"
  } else {
    "val(\{g}) == \{w} && val(\{a}) < 2147483648"
  }
  let pre = tm("\{sd_hdr_field_read(mode)} == (\{tuple}) && \{cond}")
  let facts = sd_fields(@kernel.assume_rule(pre))
  let test_ = "word_ugt(\{need},\{g})"
  let flag = sd_under(
    tm(if wait { test_ } else { "!(\{test_})" }),
    facts[1:].to_owned(),
    seq([
      rw([thm("val_ugt")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @int.asm_arith_tac,
    ]),
  )
  let result = @bool.spec_all(thm("sd_" + sd_hdr_name(mode) + "_result"))
  let rw1 = @simp.rewrite_rule(
    ths([
      facts[0],
      flag,
      @pair.thm("FST"),
      @pair.thm("SND"),
      thm("wasm_bool_zero"),
    ]),
  )(result)
  let small = if wait {
    @words.word_reduce_conv(tm("word_ilt(\{word("word(4294967295)")},word(0))"))
  } else {
    sd_under(
      tm("!word_ilt(\{a},word(0))"),
      [],
      seq([
        rw([
          @words.thm("WORD_ILT"),
          @bool.mp(at("sd_token_small", [a]), facts[2]),
        ]),
        @tactics.conv_tac(@words.word_reduce_conv),
        @int.arith_tac,
      ]),
    )
  }
  let simple = @simp.rewrite_rule(ths([small]))(rw1)
  let name = "sd_field_result_\{mode}_" +
    (if wait { "partial" } else { "full" })
  let proof = @bool.gen_all(@bool.disch(pre, simple))
  sd_closed(name, @kernel.concl(proof), proof)
}

///|
fn sd_header_field_results() -> Unit raise {
  for mode in [2, 3, 5, 6] {
    for wait in [true, false] {
      sd_header_field_reduce(mode, wait)
    }
  }
}

///|
fn sd_header_field_words(mode : Int32, path : String) -> Array[String] {
  let ws = sd_hdr_initial(sd_header_phase(mode)).cells.copy()
  for i, v in ["u", "r", "w", "a", "g"] {
    ws[i] = if i < 3 || path == "wait" { word(v) } else { word("word(0)") }
  }
  if path == "wait" {
    return ws
  }
  if mode == 2 {
    ws[7] = word("word_and(\{word("a")},word(1))")
    if path == "stored" {
      ws[1] = word("word(0)")
      ws[2] = word("word(0)")
    }
  }
  if mode == 6 {
    ws[12] = if path == "rle" {
      word("word(0)")
    } else {
      word("word_add(\{word("i")},word(1))")
    }
    ws[16] = sd_cl_new_slot()
  }
  if mode == 5 && path == "counts" {
    for i, w in sd_count_words() {
      ws[9 + i] = w
    }
    ws[12] = word("word(0)")
    ws[15] = sd_cl_clear()
  }
  if mode == 3 || mode == 31 {
    ws[14] = word(if mode == 3 { "word(1)" } else { "word(0)" })
    if mode == 3 {
      ws[8] = word("a")
    }
  }
  ws
}

///|
fn sd_header_ret(path : String) -> Int32 {
  match path {
    "wait" => 0
    "first" => 3
    "stored" => 3
    "dynamic" => 5
    "fixed" => 8
    "copy" => 4
    "width" => 6
    "rle" => 7
    "counts" => 6
    "done" => 10
    "again" => 2
    _ => 11
  }
}

///|
fn sd_header_stored_equation(mode : Int32, path : String) -> Unit raise {
  let wait = path == "wait"
  let law = @bool.spec_all(
    thm(
      if wait {
        "sd_field_result_3_partial"
      } else {
        "sd_field_result_3_full"
      },
    ),
  )
  let a = word("a")
  let count = word("count0")
  let sum = "val(\{count})+val(\{a})"
  let extra = if wait {
    "true"
  } else if mode == 3 {
    "val(\{word("sub")}) == 0"
  } else {
    "val(\{word("sub")}) == 1 && val(\{count}) <= 65535 && val(\{a}) <= 65535 && " +
    (if path == "bad" {
      "!(\{sum} == 65535)"
    } else {
      "\{sum} == 65535 && " +
      (if path == "copy" {
        "0 < val(\{count})"
      } else {
        "val(\{count}) == 0 && " +
        (if path == "done" {
          "val(\{word("last")}) == 1"
        } else {
          "!(val(\{word("last")}) == 1)"
        })
      })
    })
  }
  let pre = @bool.mk_conj(@basics.dest_imp(@kernel.concl(law)).0, tm(extra))
  let (given, numeric) = @bool.conj_pair(@kernel.assume_rule(pre))
  let reply = @bool.mp(law, given)
  let nums = sd_fields(numeric)
  let ws = sd_header_field_words(mode, path)
  let rc = word("word(\{sd_header_ret(path)})")
  let goal = tm("\{sd_hdr_output(3)} == (\{rc},\{region(sd_hdr_cells(3,ws))})")
  let add = if mode == 31 {
    [
      sd_apply(at("val_add_nowrap", [count, a]), nums, solve=g => {
        sd_arithmetic(nums, g)
      }),
    ]
  } else {
    []
  }
  let proof = sd_under(
    goal,
    nums,
    seq([
      rw([reply]),
      rw([@equal.gsym(@words.thm("VAL_EQ"))] + add),
      @tactics.conv_tac(@words.word_reduce_conv),
      @tactics.repeat_tac(
        seq([
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          rw([]),
        ]),
      ),
    ]),
  )
  let result = @bool.gen_all(@bool.disch(pre, proof))
  sd_closed("sd_header_stored_" + path, @kernel.concl(result), result)
}

///|
fn sd_header_stored_paths() -> Unit raise {
  for path in ["wait", "first", "bad", "copy", "done", "again"] {
    sd_header_stored_equation(
      if path == "wait" || path == "first" {
        3
      } else {
        31
      },
      path,
    )
  }
}

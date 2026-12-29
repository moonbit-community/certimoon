// Interpret the native words after an output pass. Use a symbolic
// count here so the nested signed minimum only occurs in the caller.

///|
fn sd_advance_cells(k : String) -> Array[String] {
  sd_adv_offsets.mapi((i, j) => {
    word(
      sd_adv_word(i)
      .replace_all(old=word(sd_adv_names[i]), new=word("c\{j}"))
      .replace_all(old=word("n"), new=k),
    )
  })
}

///|
fn sd_after_cells(
  lit : Bool,
  stored : Bool,
  k : String,
  ring : String,
) -> Array[String] {
  let args = sd_parts32()
  for i, j in sd_adv_offsets {
    args[j / 4] = sd_advance_cells(k)[i]
  }
  if stored {
    args[0] = word("word_add(\{word("c0")},\{k})")
  }
  if lit {
    args[27] = word("word(0)")
  } else {
    args[20] = word("word_sub(\{word("c80")},\{k})")
  }
  args[31] = ring
  args
}

///|
fn sd_output_phase(lit : Bool, stored : Bool, k : String) -> String {
  let done = if stored {
    "if \{word("c16")} == word(1) { word(10) } else { word(2) }"
  } else {
    "word(8)"
  }
  if lit {
    word("r10")
  } else {
    word(
      "if wasm_bool(\{k} == \{word("c80")}) == word(0) { \{word("r10")} } else { \{done} }",
    )
  }
}

///|
fn sd_hist_len() -> Unit raise {
  let _ = lemma(
    "sd_hist_len",
    "∀ n : Num, ∀ k : Num, ring_len(ring_len(n)+k) == ring_len(n+k) && ring_len(n) <= n",
    seq([
      gen,
      rw([thm("ring_len")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_advance_cells_rule() -> Unit raise {
  let k = word("k")
  let terms = sd_advance_cells(k).map(t => "val(\{t})")
  let _ = lemma(
    "sd_advance_cells",
    "∀ c56 : Word[32], ∀ c60 : Word[32], ∀ c4 : Word[32], ∀ c40 : Word[32], ∀ k : Word[32], " +
    "val(c56) <= 32768 && val(c60) < 32768 && val(k) <= 32768 && val(c4)+val(k) < 2147483648 → " +
    "\{terms[0]} == ring_len(val(c56)+val(k)) && \{terms[1]} == MOD(val(c60)+val(k),32768) && " +
    "\{terms[2]} == val(c4)+val(k) && \{terms[3]} == MOD(val(c40)+val(k),4294967296)",
    seq([
      strip,
      sd_fact("sd_advance_length", [word("c56"), k], arw([])),
      sd_fact("val_add_nowrap", [word("c60"), k], @int.asm_arith_tac),
      sd_fact("val_add_nowrap", [word("c4"), k], @int.asm_arith_tac),
      arw([
        @equal.conv_rule(
          @calc_num.num_reduce_conv,
          at("val_low_mask", ["word_add(\{word("c60")},\{k})", "15"]),
        ),
        @bool.ispecl(
          @list.List([tm(word("c40")), tm(k)]),
          @words.thm("VAL_WORD_ADD"),
        ),
        @words.thm("DIMINDEX_32"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
}

///|
fn sd_payload_obs(
  args : Array[String],
  lens : Array[@kernel.Thm],
) -> Array[@kernel.Thm] raise {
  let env = sd_parts32().mapi((i, v) => (v, args[i]))
  let range = sd_fields(sd_apply(sd_instance("sd_payload_ranges", env), lens))
  let big = sd_under(
    tm("40960 <= LENGTH(\{sd_bytes32(args)})"),
    [range[0]],
    @int.asm_arith_tac,
  )
  let window = sd_apply(
    at("sd_window_tracks", [
      sd_bytes32(args),
      args[31],
      "(pos : Num)",
      "(hist : \{bs})",
    ]),
    [big, range[3]],
  )
  let tracks = @bool.gen(
    tm("(pos : Num)"),
    @bool.gen(tm("(hist : \{bs})"), window),
  )
  sd_fields(at("sd_payload_cells", args)) + range + [tracks]
}

///|
fn sd_phase_cells(phase : String, args : Array[String]) -> Array[String] {
  let a = args.copy()
  a[3] = phase
  a
}

///|
fn sd_output_image_rule(path : String) -> Unit raise {
  let lit = path == "literal"
  let stored = path.has_prefix("stored")
  let more = path.has_suffix("_part")
  let done = path == "stored_done"
  let args = sd_point_args()
  let seed = "(seed : \{bs})"
  let out = "(out : \{bs})"
  let base = "(base : \{bs})"
  let c = "APPEND(\{base},\{args[7]})"
  let k = word("k")
  let old = sd_phase_cells(word("r10"), sd_parts32())
  let view = sd_bytes32(old)
  let window = "(window : \{bs})"
  let ph = word("ph")
  let after = sd_phase_cells(ph, sd_after_cells(lit, stored, k, window))
  let next = sd_bytes32(after)
  let b = if lit {
    "[(word(val(\{word("c112")})) : Word[8])]"
  } else {
    "(b : \{bs})"
  }
  let history = "APPEND(REVERSE(\{out}),REVERSE(\{seed}))"
  let copy = if lit {
    ""
  } else if stored {
    " && val(\{word("c0")})+val(\{k}) <= val(\{word("n")}) && val(n) < 2147483648 && APPEND(\{args[7]},\{b}) == take(LENGTH(APPEND(x,b)),\{args[3]})"
  } else {
    " && seed_copy(LENGTH(\{b}),val(\{word("c84")}),REVERSE(\{out}),\{seed}) == REVERSE(APPEND(out,b))"
  }
  let limit = if lit {
    ""
  } else {
    (if more {
      " && val(k) < val(\{word("c80")})"
    } else {
      " && val(k) == val(\{word("c80")})"
    }) +
    (if stored && !more {
      if done {
        " && val(\{word("c16")}) == 1"
      } else {
        " && !(val(\{word("c16")}) == 1)"
      }
    } else {
      ""
    })
  }
  let p = if done {
    10
  } else if more {
    if stored {
      4
    } else {
      9
    }
  } else if stored {
    2
  } else {
    8
  }
  args[2] = view
  let pre = tm(
    "sd_point(\{args.join(",")}) && sd_running(\{view}) && sd_account(\{view},v,x,y,t,\{seed},\{c},\{out}) && " +
    "LENGTH(\{old[30]}) == 8072 && LENGTH(\{old[31]}) == 32768 && LENGTH(\{window}) == 32768 && " +
    "val(\{word("c56")}) == ring_len(LENGTH(\{history})) && val(c56) <= 32768 && val(\{word("c60")}) < 32768 && " +
    "val(\{k}) <= 32768 && val(\{word("c4")})+val(k) <= val(\{word("cap")}) && val(cap) < 2147483648 && " +
    "val(\{word("c4")}) == LENGTH(y) && val(\{word("r10")}) == \{if stored {4} else if lit {8} else {9}} && val(\{word("c108")}) == \{if lit {1} else {0}} && " +
    "val(\{ph}) == \{p} && LENGTH(\{b}) == val(k) && ring_tracks(sd_slots(\{window}),MOD(val(c60)+val(k),32768),APPEND(REVERSE(APPEND(\{out},\{b})),REVERSE(\{seed})))\{copy}\{limit}",
  )
  let facts = sd_fields(@kernel.assume_rule(pre))
  let numeric = facts[7:17].to_owned() + facts[18:].to_owned()
  let by_num = g => sd_arithmetic(numeric, g)
  let advance = sd_fields(
    sd_apply(
      at("sd_advance_cells", ["c56", "c60", "c4", "c40", "k"].map(word)),
      numeric,
      solve=by_num,
    ),
  )
  let counters = if lit {
    []
  } else {
    [sd_apply(at("val_sub_nowrap", [word("c80"), k]), numeric, solve=by_num)]
  }
  if stored {
    counters.push(
      sd_apply(at("val_add_nowrap", [word("c0"), k]), numeric, solve=by_num),
    )
  }
  let obs = sd_payload_obs(old, facts) + sd_payload_obs(after, facts)
  let init = sd_unfold("sd_point", facts[0])
  let env = [("(next : \{bs})", next), ("(view : \{bs})", view)]
  let rule = sd_instance("sd_point_" + path, env)
  let hist_eq = sd_under(
    tm(
      "ring_len(val(\{word("c56")})+val(\{k})) == ring_len(LENGTH(APPEND(REVERSE(APPEND(\{out},\{b})),REVERSE(\{seed}))))",
    ),
    [facts[6], facts[16]],
    seq([
      arw([
        @lists.thm("LENGTH_APPEND"),
        @lists.thm("LENGTH_REVERSE"),
        thm("sd_hist_len"),
      ]),
      @tactics.ap_term_tac,
      @int.arith_tac,
    ]),
  )
  let moves = sd_apply(rule, facts, solve=g => {
    let simp = [thm("sd_output_view"), thm("sd_history")] +
      obs +
      advance +
      counters +
      [
        facts[16],
        @words.thm("VAL_WORD_0"),
        @lists.thm("APPEND_NIL"),
        @bool.conjunct1(@lists.thm("LENGTH")),
        @arith.thm("ADD_CLAUSES"),
      ]
    let data = facts +
      facts[18:].to_owned().map(@simp.pure_rewrite_rule(ths([facts[16]]))) +
      [init[5], init[6], hist_eq]
    let eq = @simp.rewrite_conv(ths(simp))(g)
    let proof = sd_fill(@equal.rhs(@kernel.concl(eq)), data, h => {
      sd_under(
        h,
        numeric + [init[5], hist_eq, @simp.pure_rewrite_rule(ths(obs))(init[3])],
        seq([
          @tactics.try_tac(@logic.solve(rw([facts[16], facts[17], hist_eq]))),
          @int.asm_arith_tac,
        ]),
      )
    })
    @kernel.eq_mp(@equal.sym(eq), proof)
  })
  let result = @bool.gen_all(@bool.disch(pre, moves))
  assert_true(@kernel.hyp(result).is_empty())
  @logic.record("sd_image_" + path, result, kind="theorem")
}

///|
fn sd_image_literal() -> Unit raise {
  sd_output_image_rule("literal")
}

///|
fn sd_image_match() -> Unit raise {
  sd_output_image_rule("match")
}

///|
fn sd_image_match_part() -> Unit raise {
  sd_output_image_rule("match_part")
}

///|
fn sd_image_stored_part() -> Unit raise {
  sd_output_image_rule("stored_part")
}

///|
fn sd_image_stored_block() -> Unit raise {
  sd_output_image_rule("stored_block")
}

///|
fn sd_image_stored_done() -> Unit raise {
  sd_output_image_rule("stored_done")
}

// Project exactly the facts needed at a writable output point. The
// history witnesses belong to the decoder and can differ from the
// dictionary supplied on the current call.

///|
fn sd_emit_count(path : String) -> String {
  if path == "literal" {
    word("word(1)")
  } else {
    sd_copy_size(path == "stored")
  }
}

///|
fn sd_emit_pre(path : String) -> String {
  let old = sd_phase_cells(word("r10"), sd_parts32())
  let args = sd_point_args()
  args[2] = sd_bytes32(old)
  let phase = if path == "stored" { 4 } else if path == "match" { 9 } else { 8 }
  "sd_point(\{args.join(",")}) && LENGTH(\{old[30]}) == 8072 && LENGTH(\{old[31]}) == 32768 && " +
  "val(\{word("cap")}) < 2147483648 && val(\{word("r10")}) == \{phase} && LENGTH(\{args[8]}) < val(cap)" +
  (if path == "stored" {
    " && LENGTH(\{args[7]}) < val(\{word("n")}) && val(n) < 2147483648"
  } else if path == "literal" {
    " && val(\{word("c108")}) == 1"
  } else {
    ""
  })
}

///|
fn sd_output_active_rule(path : String) -> Unit raise {
  let lit = path == "literal"
  let stored = path == "stored"
  let old = sd_phase_cells(word("r10"), sd_parts32())
  let args = sd_point_args()
  let view = sd_bytes32(old)
  args[2] = view
  let k = sd_emit_count(path)
  let seed = "(seed : \{bs})"
  let out = "(out : \{bs})"
  let c = "APPEND((base : \{bs}),\{args[7]})"
  let pre = tm(sd_emit_pre(path))
  let facts = sd_fields(@kernel.assume_rule(pre))
  let obs = sd_payload_obs(old, facts)
  let convert = @simp.pure_rewrite_rule(ths(obs))
  let at_point = sd_unfold("sd_point", facts[0])
  let counters = [convert(at_point[3]), convert(at_point[4])]
  let opened = sd_apply(at("sd_point_open", args), facts, solve=g => {
    sd_under(g, [facts[4]], seq([rw(obs), @int.asm_arith_tac]))
  })
  let (run, ex) = @bool.conj_pair(opened)
  let proof = sd_recover(ex, acct => {
    let residual = sd_unfold("sd_account", acct)[1]
    let hist = sd_unfold("sd_residual", residual)[6]
    let window = sd_unfold("sd_history", hist).map(convert)
    let clean = sd_fields(
      @bool.conjunct1(
        sd_apply(
          at("sd_output_command_" + path, [view, args[9], seed, c, out]),
          [residual],
          solve=g => sd_under(g, [], rw(obs + facts[4:].to_owned())),
        ),
      ),
    )
    let bounds = sd_fields(
      sd_apply(at("sd_output_bounds", [view]), clean + [run]),
    ).map(convert)
    let branch_ = if lit {
      []
    } else {
      sd_fields(@bool.mp(bounds[if stored { 5 } else { 6 }], facts[4]))
    }
    let numeric = facts[3:].to_owned() +
      counters +
      branch_ +
      [bounds[2], bounds[3]]
    let lengths = if lit {
      [@words.thm("VAL_WORD_1")]
    } else {
      sd_fields(
        sd_apply(
          @bool.spec_all(
            thm(if stored { "sd_stored_size" } else { "sd_match_size" }),
          ),
          numeric,
          solve=g => sd_arithmetic(numeric, g),
        ),
      )
    }
    let limit = tm(
      "0 < val(\{k}) && val(\{k}) <= 32768 && val(\{word("c4")})+val(\{k}) <= val(\{word("cap")})" +
      (if lit { "" } else { " && val(\{k}) <= val(\{word("c80")})" }) +
      (if stored {
        " && val(\{word("c0")})+val(\{k}) <= val(\{word("n")}) && val(\{word("c60")})+val(\{k}) <= 32768"
      } else {
        ""
      }),
    )
    let size = sd_fill(limit, lengths, g => {
      sd_under(
        g,
        numeric + (if lit { [] } else { lengths }),
        seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac]),
      )
    })
    let extra = if path == "match" {
      let cut = @simp.rewrite_rule(
        ths([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH_REVERSE")]),
      )(window[0])
      let n = "LENGTH(\{out})+LENGTH(\{seed})"
      let distance = tm(
        "1 <= val(\{word("c84")}) && val(c84) <= 32768 && val(c84) <= \{n}",
      )
      [
        sd_arithmetic(
          numeric + [cut, @bool.conjunct2(at("sd_hist_len", [n, "0"]))],
          distance,
        ),
      ]
    } else {
      []
    }
    let info = sd_pack([acct] + window + extra)
    let witness = @bool.list_mk_exists(
      @list.List([seed, "(base : \{bs})", out].map(tm)),
      @kernel.concl(info),
    )
    let saved = sd_under(
      witness,
      [],
      seq([sd_witness([seed, "(base : \{bs})", out]), @tactics.accept_tac(info)]),
    )
    let sub = if lit { facts[6] } else { convert(clean[3]) }
    sd_pack([run] + counters + [bounds[2], bounds[3], sub, size, saved])
  })
  let result = @bool.gen_all(@bool.disch(pre, proof))
  assert_true(@kernel.hyp(result).is_empty())
  @logic.record("sd_writable_" + path, result, kind="theorem")
}

///|
fn sd_writable_literal() -> Unit raise {
  sd_output_active_rule("literal")
}

///|
fn sd_writable_match() -> Unit raise {
  sd_output_active_rule("match")
}

///|
fn sd_writable_stored() -> Unit raise {
  sd_output_active_rule("stored")
}

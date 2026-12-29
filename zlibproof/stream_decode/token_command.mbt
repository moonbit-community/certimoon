// Interpret terminal token outcomes on every extension. An invalid
// search and a reserved symbol both cause unconditional rejection.

///|
fn sd_token_ranges() -> Unit raise {
  for (field, cap, max_) in [("len", 29, 258), ("dist", 30, 32768)] {
    let _ = lemma(
      "sd_" + field + "_params",
      "∀ idx : Num, idx < \{cap} → 1 <= EL(idx,\{field}_base) && EL(idx,\{field}_base)+EXP(2,EL(idx,\{field}_extra)) <= \{max_+1} && EL(idx,\{field}_extra) <= 13",
      seq([
        @tactics.conv_tac(@calc_num.expand_cases_conv),
        rw([thm(field + "_base"), thm(field + "_extra")]),
        @tactics.conv_tac(
          @equal.repeatc(
            @equal.changed_conv(
              @equal.thenc(
                @simp.rewrite_conv(ths([@lists.thm("EL_CONS")])),
                @calc_num.num_reduce_conv,
              ),
            ),
          ),
        ),
        rw([]),
      ]),
    )
  }
}

///|
fn sd_token_end_commands() -> Unit raise {
  let seed = "(seed : \{bs})"
  let c = "(c : \{bs})"
  let h = "(h : \{bs})"
  let p = "(p : Num)"
  let ll = "(ll : \{sd_ns})"
  let dd = "(dd : \{sd_ns})"
  let last = "(last : Bool)"
  let sym = "(sym : Num)"
  let q = "(q : Num)"
  let ph = "Tokens(\{last},\{ll},\{dd})"
  let input = "APPEND(\{c},(z : \{bs}))"
  let cmd = "seed_command(\{seed},(win : Num),\{input},ZState(\{p},REVERSE(\{h}),\{ph}))"
  let full = (s : String) => {
    "(∀ z : \{bs}, decode_symbol(\{input},\{p},\{ll},15) == (\{s},\{q}))"
  }
  let rules = [
      "seed_command", "zphase", "history", "cursor", "phase_command", "token_command",
    ].map(thm) +
    [@pair.thm("FST"), @pair.thm("SND")]
  sd_all(
    "sd_token_bad_code",
    "\{full(sym)} && (q == 0 || 285 < sym) → (∀ z : \{bs}, \{cmd} == bad_command)",
    seq([gen, @tactics.disch_tac, @logic.split_conjs(), arw(rules)]),
  )
  sd_all(
    "sd_token_end_block",
    "\{full("256")} && 0 < q → (∀ z : \{bs}, \{cmd} == (\{last},ZState(q,REVERSE(h),Header)))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have("!(\{q} == 0)", @int.asm_arith_tac),
      arw(rules),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
}

///|
fn sd_token_distance_command() -> Unit raise {
  let c = "(c : \{bs})"
  let h = "(h : \{bs})"
  let seed = "(seed : \{bs})"
  let p = "(p : Num)"
  let a = "(a : Num)"
  let i = "(i : Num)"
  let ll = "(ll : \{sd_ns})"
  let dd = "(dd : \{sd_ns})"
  let last = "(last : Bool)"
  let start = "\{a}+EL(\{i},len_extra)"
  let n = "EL(\{i},len_base)+le_bits(\{c},\{a},EL(i,len_extra))"
  let ph = "Tokens(\{last},\{ll},\{dd})"
  let input = "APPEND(\{c},(z : \{bs}))"
  let tok = "decode_symbol(\{input},\{start},\{dd},15)"
  let cmd = "seed_command(\{seed},(win : Num),\{input},ZState(\{p},REVERSE(\{h}),\{ph}))"
  let pre = "decode_symbol(\{c},\{p},\{ll},15) == (257+\{i},\{a}) && p < a && i < 29 && \{start} <= 8*LENGTH(c)"
  let rules = [
      "seed_command", "zphase", "history", "cursor", "phase_command", "token_command",
      "length_command",
    ].map(thm) +
    [@pair.thm("FST"), @pair.thm("SND")]
  sd_all(
    "sd_token_distance_command",
    "\{pre} → (∀ z : \{bs}, \{cmd} == distance_command(\{seed},(win : Num),\{input},REVERSE(\{h}),\{ph},\{n},\{tok}))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      gen,
      sd_fact(
        "sd_symbol_extension",
        [c, "(z : \{bs})", p, ll, "15", "257+\{i}", a],
        seq([arw([]), @int.asm_arith_tac]),
      ),
      sd_fact(
        "dec_prefix_bits",
        ["EL(\{i},len_extra)", c, "(z : \{bs})", a],
        @int.asm_arith_tac,
      ),
      @logic.have(
        "!(257+\{i} < 256) && !(257+i == 256) && !(285 < 257+i) && 257+i-257 == i && !(\{a} == 0)",
        @int.asm_arith_tac,
      ),
      @logic.have(
        "in_bits(\{input},\{a},EL(\{i},len_extra))",
        seq([
          rw([thm("in_bits"), @lists.thm("LENGTH_APPEND")]),
          @int.asm_arith_tac,
        ]),
      ),
      @logic.split_conjs(),
      arw(rules),
    ]),
  )
}

///|
fn sd_token_bad_distance() -> Unit raise {
  let c = "(c : \{bs})"
  let h = "(h : \{bs})"
  let seed = "(seed : \{bs})"
  let p = "(p : Num)"
  let a = "(a : Num)"
  let i = "(i : Num)"
  let j = "(j : Num)"
  let b = "(b : Num)"
  let ll = "(ll : \{sd_ns})"
  let dd = "(dd : \{sd_ns})"
  let last = "(last : Bool)"
  let start = "\{a}+EL(\{i},len_extra)"
  let ph = "Tokens(\{last},\{ll},\{dd})"
  let z = "(z : \{bs})"
  let input = "APPEND(\{c},\{z})"
  let tok = "decode_symbol(\{input},\{start},\{dd},15)"
  let cmd = "seed_command(\{seed},(win : Num),\{input},ZState(\{p},REVERSE(\{h}),\{ph}))"
  let pre = "decode_symbol(\{c},\{p},\{ll},15) == (257+\{i},\{a}) && p < a && i < 29 && \{start} <= 8*LENGTH(c)"
  let law = sd_instance("sd_token_distance_command", [])
  let apply_ = @tactics.disch_then(t => {
    let facts = sd_fields(t)
    let eq = sd_apply(law, facts)
    seq([@tactics.strip_assume_tac(t), rw([eq])])
  })
  let last_ = "(∀ z : \{bs}, \{cmd} == bad_command)"
  sd_all(
    "sd_token_bad_distance",
    "\{pre} && (∀ z : \{bs}, \{tok} == (\{j},\{b})) && (b == 0 || 30 <= j) → \{last_}",
    seq([
      gen,
      apply_,
      arw([thm("distance_command"), @pair.thm("FST"), @pair.thm("SND")]),
    ]),
  )
  let dist = "EL(\{j},dist_base)+le_bits(\{c},\{b},EL(j,dist_extra))"
  sd_all(
    "sd_token_too_far",
    "\{pre} && decode_symbol(\{c},\{start},\{dd},15) == (\{j},\{b}) && \{start} < b && j < 30 && b+EL(j,dist_extra) <= 8*LENGTH(c) && " +
    "(win : Num) <= 32768 && (ring_len(LENGTH(\{h})+LENGTH(\{seed})) < \{dist} || win < \{dist}) → \{last_}",
    seq([
      gen,
      apply_,
      gen,
      sd_fact(
        "sd_symbol_extension",
        [c, z, start, dd, "15", j, b],
        seq([arw([]), @int.asm_arith_tac]),
      ),
      sd_fact(
        "dec_prefix_bits",
        ["EL(\{j},dist_extra)", c, z, b],
        @int.asm_arith_tac,
      ),
      @logic.have("!(\{b} == 0) && !(30 <= \{j})", @int.asm_arith_tac),
      @logic.split_conjs(),
      arw([
        thm("distance_command"),
        thm("match_command"),
        @pair.thm("FST"),
        @pair.thm("SND"),
        @lists.thm("LENGTH_REVERSE"),
      ]),
      @tactics.try_tac(
        seq([
          @tactics.undisch_tac(
            tm("ring_len(LENGTH(\{h})+LENGTH(\{seed})) < \{dist}"),
          ),
          rw([thm("ring_len")]),
          @class.cond_cases_tac,
          @tactics.disch_tac,
        ]),
      ),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @int.asm_arith_tac,
    ]),
  )
}

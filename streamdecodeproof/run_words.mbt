// The largest repeat encodes 11 plus seven extra bits. Thus both
// signed comparisons in expand see the ordinary natural-number sum.

///|
fn sd_repeat_limit() -> Unit raise {
  let _ = lemma(
    "sd_repeat_limit",
    "∀ sym : Num, sd_repeat_bits(sym) <= 7 && (16 <= sym → 0 < sd_repeat_bits(sym))",
    seq([
      gen,
      rw([thm("sd_repeat_bits")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_repeat_size() -> Unit raise {
  let a = word("extra")
  let val_ = "val(\{sd_run_count})"
  let _ = lemma(
    "sd_repeat_size",
    "∀ sym : Word[32], ∀ extra : Word[32], val(extra) < 128 → 0 < \{val_} && \{val_} <= 138",
    seq([
      gen,
      @tactics.disch_tac,
      seq(
        [3, 11].map(n => {
          let v = word("word(\{n})")
          @logic.have(
            "val(word_add(\{a},\{v})) == val(extra)+\{n}",
            seq([
              @tactics.mp_tac(at("val_add_nowrap", [a, v])),
              rw([@words.word_reduce_conv(tm("val(\{v})"))]),
              @int.asm_arith_tac,
            ]),
          )
        }),
      ),
      rw([thm("sd_repeat_count")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      arw([@words.thm("VAL_WORD_1")]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_run_arithmetic() -> Unit raise {
  let i = word("i")
  let n = word("num")
  let l = word("nl")
  let d = word("nd")
  let total = sd_run_total
  let a = word("word_add(\{n},\{i})")
  let b = word("word_add(\{i},\{n})")
  let pre = tm(
    "val(\{i}) < val(\{l})+val(\{d}) && val(nl) <= 286 && val(nd) <= 32 && val(\{n}) <= 138",
  )
  let f = sd_fields(@kernel.assume_rule(pre))
  let sums = [(n, i), (i, n), (l, d)].map(pair => {
    sd_apply(at("val_add_nowrap", [pair.0, pair.1]), f, solve=g => {
      sd_arithmetic(f, g)
    })
  })
  let small = [a, b, total].map(w => {
    sd_apply(at("sd_token_small", [w]), f, solve=g => sd_arithmetic(f + sums, g))
  })
  let goal = tm(
    "val(\{b}) == val(\{i})+val(\{n}) && (word_igt(\{a},\{total}) == (val(\{l})+val(\{d}) < val(i)+val(num))) && (word_ilt(\{b},\{total}) == (val(i)+val(num) < val(nl)+val(nd)))",
  )
  let proof = sd_under(
    goal,
    [],
    seq([
      rw([@words.thm("WORD_IGT"), @words.thm("WORD_ILT")] + small + sums),
      @int.arith_tac,
    ]),
  )
  let result = @bool.gen_all(@bool.disch(pre, proof))
  sd_closed("sd_run_arithmetic", @kernel.concl(result), result)
}

///|
fn sd_run_addresses() -> Unit raise {
  let i = word("i")
  let p = word("p")
  let b = word("word(256)")
  let a = word("word(255)")
  let _ = lemma(
    "sd_run_address",
    "∀ p : Word[32], ∀ i : Word[32], val(p)+40960 <= 4294967296 && val(i) <= 318 → " +
    "val(\{sd_pre_addr}) == val(p)+255 && val(word_add(p,\{sd_run_base})) == val(p)+256+val(i)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "val(\{sd_run_base}) == val(i)+256",
        seq([
          @tactics.mp_tac(at("val_add_nowrap", [i, b])),
          rw([@words.word_reduce_conv(tm("val(\{b})"))]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.mp_tac(at("val_add_nowrap", [p, a])),
      @tactics.mp_tac(at("val_add_nowrap", [p, word(sd_run_base)])),
      rw([@words.word_reduce_conv(tm("val(\{a})"))]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_run_decode() -> Unit raise {
  let c = "(c : \{bs})"
  let lens = "(lens : \{sd_ns})"
  let b = "(b : Num)"
  let q = "(q : Num)"
  let s = "val(\{word("sym")})"
  let a = word("extra")
  let i = "val(\{word("i")})"
  let k = "sd_repeat_bits(\{s})"
  let v = word("priorval")
  let num = "val(\{sd_run_count})"
  let width = "val(sd_repeat_byte(\{word("sym")},\{v}))"
  let read = "read_run(\{c},\{lens},(\{s},\{b}))"
  let pre = tm(
    "\{s} < 19 && 0 < \{b} && \{q} == b+\{k} && q <= 8*LENGTH(\{c}) && val(\{a}) == le_bits(c,b,\{k}) && " +
    "LENGTH(\{lens}) == \{i} && ALL((w : Num) => w <= 15,lens) && (\{s} == 16 → !(\{i} == 0) && val(\{v}) == LAST(\{lens}))",
  )
  let f = sd_fields(@kernel.assume_rule(pre))
  let bits = @bool.conjunct1(at("sd_repeat_limit", [s]))
  let bound = sd_under(
    tm("EXP(2,\{k}) <= 128"),
    [bits],
    seq([
      rw([arith("128 == EXP(2,7)"), @arith.thm("LE_EXP")]),
      @int.asm_arith_tac,
    ]),
  )
  let small = sd_arithmetic(
    [f[4], at("le_bits_bound", [k, c, b]), bound],
    tm("val(\{a}) < 128"),
  )
  let size = sd_fields(@bool.mp(at("sd_repeat_size", [word("sym"), a]), small))
  let correct = @bool.mp(at("sd_repeat_correct", [c, lens, b, v, s]), f[0])
  let applied = sd_under(
    tm("\{read} == (\{q},\{num},\{width})"),
    [],
    seq([
      @tactics.mp_tac(correct),
      rw([@equal.sym(f[4]), @words.thm("WORD_VAL"), thm("in_bits"), f[2]]),
      @tactics.disch_then(t => @tactics.match_mp_tac(t)),
      @tactics.mp_tac(f[7]),
      rw([f[5]]),
      @tactics.disch_tac,
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
      ),
      g => @tactics.accept_tac(sd_arithmetic(sd_numbers(f), g.1))(g),
    ]),
  )
  let shape = sd_fields(
    sd_apply(
      sd_instance("sd_run_shape", [
        ("(sym : Num)", s),
        ("(num : Num)", num),
        ("(width : Num)", width),
      ]),
      [applied, size[0]],
    ),
  )
  let done = @bool.gen_all(
    @bool.disch(pre, sd_pack([applied] + size + [@bool.mp(shape[3], f[6])])),
  )
  sd_closed("sd_run_decode", @kernel.concl(done), done)
}

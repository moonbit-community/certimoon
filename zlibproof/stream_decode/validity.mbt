// Decode the guard at the head of valid. All arithmetic below is over
// the read-back u32s. A signed comparison is used only after its operands
// have been narrowed by preceding guards.

///|
fn sd_guard_rules() -> Unit raise {
  let w = @words.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let num = @tactics.conv_tac(@words.word_reduce_conv)
  let vars = "∀ ok : Bool, ∀ t : Word[32], "
  let choose = seq([
    gen,
    @class.bool_cases_tac(tm("(ok : Bool)")),
    rw([]),
    num,
    rw([]),
  ])
  let _ = lemma(
    "sd_guard_next",
    vars +
    "(((if ok { t } else { word(1) }) == word(0)) == (ok && t == word(0)))",
    choose,
  )
  let _ = lemma(
    "sd_guard_skip",
    vars +
    "(((if ok { word(0) } else { t }) == word(0)) == (!ok → t == word(0)))",
    choose,
  )
  let _ = lemma(
    "sd_guard_when",
    vars +
    "(((if ok { t } else { word(0) }) == word(0)) == (ok → t == word(0)))",
    choose,
  )
  let _ = lemma(
    "sd_guard_nonzero",
    vars +
    "(((if ok { word(1) } else { t }) == word(0)) == (!ok && t == word(0)))",
    choose,
  )
  for (op, b) in [("and", "&&"), ("or", "||")] {
    let _ = lemma(
      "sd_bool_" + op,
      "∀ a : Bool, ∀ b : Bool, word_\{op}(wasm_bool(a),wasm_bool(b)) == wasm_bool(a \{b} b)",
      seq([
        gen,
        @class.bool_cases_tac(tm("(a : Bool)")),
        @class.bool_cases_tac(tm("(b : Bool)")),
        rw([@wasm.thm("wasm_bool")]),
        num,
        rw([]),
      ]),
    )
  }
  let _ = lemma(
    "sd_val_word",
    "∀ n : Num, n < 4294967296 → val((word(n) : Word[32])) == n",
    seq([
      strip,
      rw([w("VAL_WORD"), w("DIMINDEX_32")]),
      calc,
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
    ]),
  )
  let _ = lemma(
    "sd_cell_val",
    "∀ xs : \{bs}, ∀ i : Num, val((word(sd_at(xs,i)) : Word[32])) == sd_at(xs,i)",
    seq([
      gen,
      @tactics.match_mp_tac(thm("sd_val_word")),
      @tactics.match_accept_tac(thm("sd_at_bound")),
    ]),
  )
  let _ = lemma(
    "sd_ival_word",
    "∀ n : Num, n < 2147483648 → ival((word(n) : Word[32])) == int_of_num(n)",
    seq([
      strip,
      @tactics.mp_tac(
        @bool.ispec(tm(word("word((n : Num))")), w("IVAL_EQ_VAL")),
      ),
      rw([w("DIMINDEX_32")]),
      calc,
      @logic.have(
        "val((word((n : Num)) : Word[32])) == n",
        seq([@tactics.match_mp_tac(thm("sd_val_word")), @int.asm_arith_tac]),
      ),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_low_mask",
    "∀ n : Num, n < 16 → val((word_sub(word_jshl(word(1),word(n)),word(1)) : Word[32])) == EXP(2,n)-1",
    seq([@tactics.conv_tac(@calc_num.expand_cases_conv), num, calc, rw([])]),
  )
  let _ = lemma(
    "sd_phase_test",
    "∀ a : Word[32], (!word_ile(a,word(0)) && !word_igt(a,word(22))) == (1 <= val(a) && val(a) <= 22)",
    seq([
      gen,
      @tactics.mp_tac(@bool.ispec(tm(word("a")), w("VAL_BOUND"))),
      rw([w("WORD_ILE"), w("WORD_IGT"), w("ival"), w("DIMINDEX_32")]),
      num,
      calc,
      @tactics.conv_tac(@int.int_reduce_conv),
      rw([]),
      @class.cond_cases_tac,
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_guard_check(tree : CheckTree) -> Unit raise {
  guard tree is Test(e, _, _, _) else { raise Failure("missing state check") }
  def("sd_guard", "sd_guard(\{sd_xs}) == (\{word(e.value)} == word(0))")
  let expand = [
    "sd_guard", "sd_guard_next", "sd_guard_skip", "sd_guard_when", "sd_guard_nonzero",
    "sd_bool_and", "sd_bool_or", "wasm_bool_zero",
  ].map(thm)
  let left = @equal.rhs(
    @kernel.concl(@simp.rewrite_conv(ths(expand))(tm("sd_guard(\{sd_xs})"))),
  )
  let right = @equal.rhs(
    @kernel.concl(
      @simp.rewrite_conv(ths([thm("sd_common"), thm("sd_private")]))(
        tm("sd_common(\{sd_xs}) && sd_private(xs)"),
      ),
    ),
  )
  let guards = sd_fields(@kernel.assume_rule(left))
  let fields = sd_fields(@kernel.assume_rule(right))
  assert_eq(guards.length(), 29)
  assert_eq(fields.length(), 29)
  let phase = @bool.spec(tm(word(sd_cell_value("12"))), thm("sd_phase_test"))
  let phase = @simp.pure_rewrite_rule(ths([thm("sd_cell_val")]))(phase)
  let allowed = @kernel.eq_mp(phase, @bool.conj(guards[0], guards[1]))
  let tests = @kernel.eq_mp(@equal.sym(phase), @bool.conj(fields[0], fields[1]))
  let passed = [@bool.conjunct1(allowed), @bool.conjunct2(allowed)]
  let checks = [@bool.conjunct1(tests), @bool.conjunct2(tests)]
  let mask = lemma(
    "sd_mask_positive",
    "∀ n : Num, n < 16 → 0 < EXP(2,n)",
    seq([
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let cell = (i : Int32) => "sd_at(\{sd_xs},\{i})"
  for k = 2; k < 29; k = k + 1 {
    let deps = match k {
      11 | 16 | 18 => [k - 1]
      14 => [12]
      19 | 20 => [15, 17]
      _ => []
    }
    let extra = match k {
      11 | 16 | 18 => {
        let off = if k == 11 { 52 } else if k == 16 { 68 } else { 76 }
        let n = tm(cell(off))
        [
          sd_from_limits(
            @bool.spec(n, thm("sd_low_mask")),
            deps.map(j => fields[j]),
          ),
          sd_from_limits(@bool.spec(n, mask), deps.map(j => fields[j])),
        ]
      }
      14 => [sd_from_limits(at("sd_ival_word", [cell(56)]), [fields[12]])]
      19 =>
        [
          sd_from_limits(
            at("sd_ival_word", [cell(68) + "+" + cell(76)]),
            deps.map(j => fields[j]),
          ),
        ]
      20 =>
        [
          sd_from_limits(at("sd_ival_word", [cell(68)]), [fields[15]]),
          sd_from_limits(at("sd_ival_word", [cell(76)]), [fields[17]]),
        ]
      _ => []
    }
    let goal = @basics.mk_eq(
      @kernel.concl(guards[k]),
      @kernel.concl(fields[k]),
    )
    let goal = extra.rev_fold(init=goal, (acc, t) => {
      @bool.mk_imp(@kernel.concl(t), acc)
    })
    let eq = @tactics.prove(
      goal,
      seq([
        @tactics.repeat_tac(@tactics.disch_tac),
        sd_numeric(),
        @int.asm_arith_tac,
      ]),
    )
    let reverse = extra.fold(init=eq, (acc, t) => {
      let evidence = deps.fold(init=t, (pr, j) => @bool.prove_hyp(fields[j], pr))
      @bool.mp(acc, evidence)
    })
    checks.push(@kernel.eq_mp(@equal.sym(reverse), fields[k]))
    let forward = extra.fold(init=eq, (acc, t) => {
      let evidence = deps.fold(init=t, (pr, j) => @bool.prove_hyp(passed[j], pr))
      @bool.mp(acc, evidence)
    })
    let fact = @kernel.eq_mp(forward, guards[k])
    passed.push(fact)
  }
  let all = @bool.conj(
    sd_pack(passed[:15].to_owned()),
    sd_pack(passed[15:].to_owned()),
  )
  let proof = @bool.imp_antisym_rule(
    @bool.disch(left, all),
    @bool.disch(right, sd_pack(checks)),
  )
  let _ = lemma(
    "sd_guard_correct",
    "∀ xs : \{bs}, sd_guard(xs) == (sd_common(xs) && sd_private(xs))",
    seq([
      gen,
      rw(expand + [thm("sd_common"), thm("sd_private")]),
      @tactics.accept_tac(proof),
    ]),
    kind="theorem",
  )
}

///|
fn sd_from_limits(
  rule : @kernel.Thm,
  limits : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let pre = @basics.dest_imp(@kernel.concl(rule)).0
  let needs = limits.map(t => @kernel.concl(t))
  let sufficient = @tactics.prove(
    @bool.mk_imp(@bool.list_mk_conj(@list.List(needs)), pre),
    @int.arith_tac,
  )
  @bool.mp(rule, @bool.mp(sufficient, sd_pack(needs.map(@kernel.assume_rule))))
}

///|
fn sd_numeric() -> @tactics.Tactic raise {
  let w = @words.thm
  seq([
    arw([
      @equal.gsym(w("WORD_ADD")),
      w("WORD_ILT"),
      w("WORD_ILE"),
      w("WORD_IGT"),
      w("WORD_IGE"),
      thm("val_ugt"),
      thm("val_ule"),
      @equal.gsym(w("VAL_EQ")),
      thm("sd_cell_val"),
    ]),
    @tactics.conv_tac(@words.word_reduce_conv),
    rw(
      ["INT_OF_NUM_LT", "INT_OF_NUM_LE", "INT_OF_NUM_GT", "INT_OF_NUM_GE"].map(
        @int.thm,
      ),
    ),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    rw([]),
  ])
}

///|
fn sd_check_phases(tree : CheckTree) -> Unit raise {
  guard tree is Test(_, _, _, tail) else {
    raise Failure("missing state check")
  }
  def("sd_phase_result", "sd_phase_result(\{sd_xs}) == \{word(tail.result())}")
  let cond = lemma(
    "sd_if_zero",
    "∀ c : Bool, ∀ x : Word[32], ∀ y : Word[32], " +
    "(((if c { x } else { y }) == word(0)) == (if c { x == word(0) } else { y == word(0) }))",
    seq([gen, @class.bool_cases_tac(tm("(c : Bool)")), rw([])]),
  )
  let split = lemma(
    "sd_split_verdict",
    "∀ xs : \{bs}, sd_verdict(xs) == (if sd_guard(xs) { sd_phase_result(xs) } else { word(0) })",
    rw(["sd_verdict", "sd_guard", "sd_phase_result"].map(thm)),
  )
  let mut choose = arith("∀ n : Num, 22 <= n && n <= 22 → n == 22")
  for k = 21; k >= 1; k = k - 1 {
    let tail = Array::makei(22 - k, j => "n == \{k + 1 + j}").join(" || ")
    let step = arith(
      "∀ n : Num, \{k} <= n && n <= 22 → n == \{k} || (\{k + 1} <= n && n <= 22)",
    )
    choose = @tactics.prove(
      tm("∀ n : Num, \{k} <= n && n <= 22 → n == \{k} || \{tail}"),
      seq([
        strip,
        @tactics.mp_tac(@bool.spec(tm("(n : Num)"), step)),
        arw([]),
        strip,
        @tactics.first(
          @list.List([
            @logic.solve(seq([@tactics.disj1_tac, arw([])])),
            @logic.solve(
              seq([@tactics.disj2_tac, @tactics.match_mp_tac(choose), arw([])]),
            ),
          ]),
        ),
      ]),
    )
  }
  let lemmas = [
    "(if a { b } else { false }) == (a && b)", "(if a { b } else { true }) == (!a || b)",
    "(if a { true } else { b }) == (a || b)", "(if a { false } else { b }) == (!a && b)",
  ].map(str => @class.taut(tm(str)))
  let rules = [
      cond,
      thm("sd_bool_and"),
      thm("sd_bool_or"),
      thm("wasm_bool_zero"),
      @words.thm("WORD_OR_EQ_0"),
    ] +
    lemmas
  let cell = (i : Int32) => "sd_at(\{sd_xs},\{i})"
  let faux_test = lemma(
    "sd_faux_test",
    "∀ n : Num, n < 4294967296 → ((!(ival((word(n) : Word[32])) > int_of_num(0)) || !(n <= 65535)) == (!(0 < n) || !(n <= 65535)))",
    seq([
      strip,
      @class.asm_cases_tac(tm("(n : Num) <= 65535")),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              sd_fact("sd_ival_word", ["(n : Num)"], @int.asm_arith_tac),
              arw([@int.thm("INT_OF_NUM_GT")]),
              @int.asm_arith_tac,
            ]),
          ),
          @logic.solve(arw([])),
        ]),
      ),
    ]),
  )
  let faux_cell = @bool.mp(
    @bool.ispec(tm(cell(132)), faux_test),
    at("sd_at_bound", [sd_xs, "132"]),
  )
  let _ = lemma(
    "sd_phase_correct",
    "∀ xs : \{bs}, sd_common(xs) && sd_private(xs) → " +
    "(!(sd_phase_result(xs) == word(0)) == sd_valid(xs))",
    seq([
      gen,
      @tactics.disch_then(t => {
        let (common, priv_) = @bool.conj_pair(t)
        let fields = sd_fields(
          @simp.pure_rewrite_rule(ths([thm("sd_common"), thm("sd_private")]))(t),
        )
        let phase = @bool.mp(
          @bool.spec(tm(cell(12)), choose),
          @bool.conj(fields[0], fields[1]),
        )
        let narrow = (rule : String, x : String, idx : Array[Int32]) => {
          let bound = sd_from_limits(at(rule, [x]), idx.map(k => fields[k]))
          idx.fold(init=bound, (pr, k) => @bool.prove_hyp(fields[k], pr))
        }
        let pairs = [
          (44, 7),
          (56, 12),
          (68, 15),
          (108, 21),
          (88, 23),
          (92, 24),
          (96, 25),
          (100, 26),
          (80, 27),
          (84, 28),
        ]
        let small = pairs.map(p => narrow("sd_ival_word", cell(p.0), [p.1])) +
          [
            narrow("sd_ival_word", cell(88) + "+" + cell(92), [23, 24]),
            narrow("sd_val_word", cell(68) + "+" + cell(52) + "+" + cell(76), [
              10, 15, 17,
            ]),
          ]
        let before = rw([common, priv_, thm("sd_valid"), thm("sd_phase_result")])
        let single = seq([
          arw(rules),
          @tactics.conv_tac(@words.word_reduce_conv),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          rw(rules),
          rw(
            [
              @equal.gsym(@words.thm("WORD_ADD")),
              @words.thm("WORD_ILT"),
              @words.thm("WORD_ILE"),
              @words.thm("WORD_IGT"),
              @words.thm("WORD_IGE"),
              @equal.gsym(@words.thm("VAL_EQ")),
            ] +
            small,
          ),
          sd_numeric(),
          rw(rules + [faux_cell]),
          @int.arith_tac,
        ])
        seq([before, @tactics.strip_assume_tac(phase), single])
      }),
    ]),
  )
  let _ = lemma(
    "sd_verdict_correct",
    "∀ xs : \{bs}, !(sd_verdict(xs) == word(0)) == sd_valid(xs)",
    seq([
      gen,
      rw([split, thm("sd_guard_correct")]),
      @class.cond_cases_tac,
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([@tactics.match_mp_tac(thm("sd_phase_correct")), arw([])]),
          ),
          @logic.solve(
            seq([
              rw([thm("sd_valid")]),
              @tactics.first_assum(t => @tactics.mp_tac(t)),
              @tactics.conv_tac(@class.taut),
            ]),
          ),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

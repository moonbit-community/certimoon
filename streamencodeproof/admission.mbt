// Convert unsigned array lengths and mathematical slice limits to the
// signed comparisons and unsigned field checks in step_entry.

///|
let legal_fields : String = "mode <= 2 && format <= 2 && 1 <= phase && phase <= 4 && " +
  "se_required(mode) <= len && len < 2147483648 && tablelen < 2147483648 && (format == 2 → 8192 <= tablelen) && " +
  "srclen < 2147483648 && dstlen < 2147483648 && i+n <= srclen && j+cap <= dstlen && act <= 2 && " +
  "(phase == 1 || (n == 0 && (if phase == 4 { act == 2 } else { act == 1 }))) && hist <= 32768 && rawlen <= 32768 && " +
  "drainoff <= endpos && endpos <= 32800 && tailbits < 8"

///|
fn se_step_inputs() -> Array[(String, String)] {
  validation_vars().map(v => {
    if ["p", "src", "dst", "tab"].contains(v) {
      (word(v), word(v))
    } else if v == "blockwidth" {
      (word(v), word("word(32768)"))
    } else {
      (word(v), word("word((" + v + " : Num))"))
    }
  })
}

///|
fn checked_entry() -> Unit raise {
  let names = validation_vars().filter(v => v != "blockwidth")
  let actuals = se_step_inputs()
  let substitutions = @list.List(actuals.map(p => (tm(p.1), tm(p.0))))
  let bind = names
    .map(v => {
      "∀ " +
      v +
      " : " +
      (if ["p", "src", "dst", "tab"].contains(v) { "Word[32]" } else { "Num" }) +
      ", "
    })
    .join("")
  let zero = " == word(0)"
  let term = tm(
    bind +
    legal_fields +
    " → se_check_0(" +
    actuals.map(p => p.1).join(",") +
    ")" +
    zero,
  )
  let w = @words.thm
  let tests = checks()
  let source = (k : Int32) => {
    @kernel.vsubst(substitutions, tm(word(tests[k].result(0)) + zero))
  }
  let vars = "∀ ok : Bool, ∀ t : Word[32], "
  let choose = seq([
    gen,
    @class.bool_cases_tac(tm("(ok : Bool)")),
    arw([]),
    @tactics.conv_tac(@words.word_reduce_conv),
    rw([]),
  ])
  let onward = lemma(
    "se_guard_next",
    vars + "(((if ok {t} else {word(1)}) == word(0)) == (ok && t == word(0)))",
    choose,
  )
  let cond = lemma(
    "se_guard_skip",
    vars + "(((if ok {word(0)} else {t}) == word(0)) == (!ok → t == word(0)))",
    choose,
  )
  let eq = arith("1 < 4294967296 && 2 < 4294967296")
  let rs = [
    onward,
    cond,
    thm("enc_sub"),
    thm("enc_range_or"),
    thm("se_bool_and"),
    thm("wasm_bool_zero"),
    w("WORD_ILT"),
    w("WORD_ILE"),
    w("WORD_IGT"),
    thm("val_ugt"),
    thm("enc_std_small"),
    thm("zval"),
    thm("enc_test"),
    @int.thm("INT_OF_NUM_LT"),
    @int.thm("INT_OF_NUM_LE"),
    @int.thm("INT_OF_NUM_GT"),
    eq,
  ]
  let limits = [
    [0, 4, 5],
    [0, 4, 5],
    [0, 1, 2, 3],
    [1, 6, 7],
    [8, 9, 10, 11, 12],
    [2, 3, 13],
    [14, 15, 16, 17, 18],
  ]
  let below = [
    ["len"],
    ["mode", "len"],
    ["mode", "format", "phase"],
    ["format", "tablelen"],
    ["n", "cap", "i", "j", "srclen-n", "dstlen-cap"],
    ["phase"],
    ["hist", "rawlen", "drainoff", "endpos", "tailbits"],
  ]
  let free = (v : String) => {
    if v.contains("-") {
      if v == "srclen-n" {
        "(srclen : Num)-(n : Num)"
      } else {
        "(dstlen : Num)-(cap : Num)"
      }
    } else {
      "(" + v + " : Num)"
    }
  }
  let _ = @logic.lemma_term(
    "se_validated",
    term,
    seq([
      gen,
      @tactics.disch_then(h => {
        let hs = se_fields(h)
        let checked = []
        for i, indices in limits {
          let premise = se_pack(indices.map(k => hs[k]))
          let need = @bool.mk_imp(@kernel.concl(premise), source(i))
          let more = if i == 4 {
            [
              have("(n : Num) <= (srclen : Num)", @int.asm_arith_tac),
              have("(cap : Num) <= (dstlen : Num)", @int.asm_arith_tac),
              have("(act : Num) < 4294967296", @int.asm_arith_tac),
            ]
          } else {
            []
          }
          let sizes = if i <= 1 {
            [
              @tactics.undisch_tac(
                tm("se_required((mode : Num)) <= (len : Num)"),
              ),
              rw([thm("se_required")]),
              @tactics.repeat_tac(seq([@class.cond_cases_tac, rw([])])),
              @tactics.disch_tac,
            ]
          } else {
            []
          }
          let check = if i == 5 {
            @tactics.thenl(
              seq([@tactics.disch_tac, @logic.split_conjs()]),
              @list.List([
                arw([@wasm.thm("wasm_bool")]),
                seq([
                  have(
                    "(phase : Num) == 1 || (phase : Num) == 2 || (phase : Num) == 3 || (phase : Num) == 4",
                    @int.asm_arith_tac,
                  ),
                  @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
                  @tactics.pop_assum(ph => {
                    seq([
                      @tactics.rule_assum_tac(
                        @simp.rewrite_rule(
                          ths([
                            ph,
                            arith(
                              "!(1 == 4) && !(2 == 1) && !(2 == 4) && !(3 == 1) && !(3 == 4) && !(4 == 1)",
                            ),
                          ]),
                        ),
                      ),
                      @tactics.assume_tac(ph),
                    ])
                  }),
                  arw([@wasm.thm("wasm_bool")]),
                  @tactics.try_tac(@tactics.conv_tac(@words.word_reduce_conv)),
                  rw([]),
                  @tactics.try_tac(@tactics.conv_tac(@words.word_reduce_conv)),
                  rw([]),
                ]),
              ]),
            )
          } else {
            seq(
              [@tactics.disch_tac, @logic.split_conjs()] +
              more +
              below[i].map(v => {
                have(free(v) + " < 2147483648", @int.asm_arith_tac)
              }) +
              below[i].map(v => {
                have(free(v) + " < 4294967296", @int.asm_arith_tac)
              }) +
              [
                @simp.asm_simp_tac(ths(rs)),
                @tactics.conv_tac(@words.word_reduce_conv),
                rw([
                  @int.thm("INT_OF_NUM_LT"),
                  @int.thm("INT_OF_NUM_LE"),
                  @int.thm("INT_OF_NUM_GT"),
                ]),
              ] +
              sizes +
              [@int.asm_arith_tac],
            )
          }
          let done = @tactics.prove(need, check)
          checked.push(@bool.mp(done, premise))
        }
        rw(Array::makei(7, k => thm("se_check_\{k}")) + checked)
      }),
    ]),
    kind="theorem",
    doc="Every well-sized fragment with valid offsets, phase, action, carry and CRC table passes all seven binary rejection gates.",
  )
}

// NUL-byte scan specification and byte-zero-extension rule for gzip headers.

///|
fn sd_scan_nul_rules() -> Unit raise {
  let b = "(b : Word[8])"
  let bs_ = "(bs : \{bs})"
  let eq = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
    tm(
      "(sd_scan_nul : (\{bs}) -> Num)(NIL) == 0 && " +
      "sd_scan_nul(CONS(\{b},\{bs_})) == (if b == word(0) { 0 } else { SUC(sd_scan_nul(bs)) })",
    ),
  )
  @logic.record("sd_scan_nul", eq, kind="definition")
  let _ = lemma(
    "sd_scan_nul_bound",
    "∀ xs : \{bs}, sd_scan_nul(xs) <= LENGTH(xs) && " +
    "(∀ j : Num, j < sd_scan_nul(xs) → !(EL(j,xs) == word(0))) && " +
    "(sd_scan_nul(xs) < LENGTH(xs) → EL(sd_scan_nul(xs),xs) == word(0))",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([rw([eq, @lists.thm("LENGTH")]), @int.arith_tac]),
        seq([
          rw([eq, @lists.thm("LENGTH")]),
          @tactics.thenl(
            @class.cond_cases_tac,
            @list.List([
              seq([
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
                seq([@tactics.disch_tac, arw([@lists.thm("EL"), @lists.thm("HD")])]),
              ]),
              seq([
                @logic.split_conjs(),
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    @int.asm_arith_tac,
                    @tactics.thenl(
                      @tactics.conj_tac,
                      @list.List([
                        seq([
                          @tactics.x_gen_tac(tm("(j : Num)")),
                          @tactics.thenl(
                            @tactics.struct_cases_tac(
                              @bool.spec(tm("(j : Num)"), @nums.thm("num_CASES")),
                            ),
                            @list.List([
                              arw([@lists.thm("EL"), @lists.thm("HD")]),
                              seq([
                                rw([@lists.thm("EL"), @lists.thm("TL"), @arith.thm("LT_SUC")]),
                                @tactics.disch_tac,
                                @tactics.first_assum(t => @tactics.match_mp_tac(t)),
                                arw([]),
                              ]),
                            ]),
                          ),
                        ]),
                        seq([
                          rw([@lists.thm("EL"), @lists.thm("TL"), @arith.thm("LT_SUC")]),
                          @tactics.disch_tac,
                          @tactics.first_assum(t => @tactics.match_mp_tac(t)),
                          arw([]),
                        ]),
                      ]),
                    ),
                  ]),
                ),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_zx8_zero",
    "∀ b : Word[8], ((word_zx(b) : Word[32]) == word(0)) == (b == word(0))",
    seq([
      gen,
      rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_val_zx8"), @words.thm("VAL_WORD_0")]),
    ]),
  )
}

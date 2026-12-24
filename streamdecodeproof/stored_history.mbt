// The stored pass stops exactly at a ring boundary, so its bulk write
// occupies one contiguous interval even when the next position is zero.

///|
fn sd_stored_history() -> Unit raise {
  let p = "(p : Num)"
  let k = "(k : Num)"
  let i = "(i : Num)"
  let pos = "MOD(\{p}+\{k},32768)"
  let env = "∀ p : Num, ∀ k : Num, "
  let can = "p < 32768 && p+k <= 32768"
  let _ = lemma(
    "sd_end_position",
    env + can + " → \{pos} == (if p+k == 32768 { 0 } else { p+k })",
    seq([
      strip,
      @class.cond_cases_tac,
      @tactics.match_mp_tac(@arith.thm("MOD_UNIQ")),
      @tactics.first(
        @list.List(
          ["1", "0"].map(q => {
            @logic.solve(seq([@tactics.exists_tac(tm(q)), @int.asm_arith_tac]))
          }),
        ),
      ),
    ]),
  )
  let slot = "ring_slot(\{pos},\{i})"
  let _ = lemma(
    "sd_stored_slot",
    env +
    "∀ i : Num, \{can} && i < 32768 → " +
    "((i < k → p <= \{slot} && \{slot} < p+k && \{slot}-p == k-SUC(i)) && " +
    "(k <= i → \{slot} == ring_slot(p,i-k) && (\{slot} < p || p+k <= \{slot})))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_end_position", [p, k], arw([])),
      arw([thm("ring_slot")]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
      @int.asm_arith_tac,
    ]),
  )
  let data = "(data : \{bs})"
  let count = "LENGTH(\{data})"
  let j = "(j : Num)"
  let after = "MOD(\{p}+\{count},32768)"
  let at_ = "ring_slot(\{after},\{j})"
  let guard_ = "\{p}+\{count} <= 32768"
  let rty = "(Num) -> Word[8]"
  let _ = lemma(
    "sd_stored_history",
    "∀ r : \{rty}, ∀ s : \{rty}, ∀ p : Num, ∀ h : \{bs}, ∀ data : \{bs}, " +
    "ring_tracks(r,p,h) && \{guard_} && " +
    "(∀ a : Num, a < 32768 → s(a) == (if p <= a && a < p+LENGTH(data) { EL(a-p,data) } else { r(a) })) → " +
    "ring_tracks(s,\{after},APPEND(REVERSE(data),h))",
    seq([
      rw([
        thm("ring_tracks"),
        @lists.thm("LENGTH_APPEND"),
        @lists.thm("LENGTH_REVERSE"),
      ]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "\{after} < 32768",
        seq([rw([@arith.thm("MOD_LT_EQ")]), @int.arith_tac]),
      ),
      arw([]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "\{at_} < 32768",
        seq([
          @tactics.mp_tac(at("ring_slot_range", [after, j])),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.first_assum(t => {
        let h = @bool.spec(tm(at_), t)
        if @basics.aconv(
            @basics.dest_imp(@kernel.concl(h)).0,
            tm("\{at_} < 32768"),
          ) {
          @tactics.mp_tac(h)
        } else {
          @tactics.no_tac
        }
      }),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          @tactics.first_assum(u => @tactics.accept_tac(u)),
          @tactics.disch_then(u => {
            rw([u, @lists.thm("EL_APPEND"), @lists.thm("LENGTH_REVERSE")])
          }),
        ]),
      ),
      @tactics.mp_tac(at("sd_stored_slot", [p, count, j])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
      ),
      @logic.split_conjs(),
      @tactics.thenl(
        @class.asm_cases_tac(tm("\{j} < \{count}")),
        @list.List([
          seq([
            @logic.have(
              "\{p} <= \{at_} && \{at_} < \{p}+\{count} && \{at_}-\{p} == \{count}-SUC(\{j})",
              @int.asm_arith_tac,
            ),
            @logic.split_conjs(),
            @tactics.mp_tac(at("history_forward", ["REVERSE(\{data})", j])),
            arw([@lists.thm("REVERSE_REVERSE"), @lists.thm("LENGTH_REVERSE")]),
            @tactics.disch_then(u => @tactics.accept_tac(@equal.sym(u))),
          ]),
          seq([
            @logic.have(
              "\{at_} == ring_slot(\{p},\{j}-\{count}) && !(\{p} <= \{at_} && \{at_} < \{p}+\{count})",
              @int.asm_arith_tac,
            ),
            @logic.split_conjs(),
            @tactics.first_assum(t => {
              let h = @bool.spec(tm("\{j}-\{count}"), t)
              if @basics.is_conj(@basics.dest_imp(@kernel.concl(h)).0) {
                @tactics.mp_tac(h)
              } else {
                @tactics.no_tac
              }
            }),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                @int.asm_arith_tac,
                seq([
                  @tactics.disch_tac,
                  @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
                  @int.asm_arith_tac,
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

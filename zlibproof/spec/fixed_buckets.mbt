// Choose the last base no larger than the value. In particular the
// length-258 bucket takes precedence over the last extra bit of 284.

///|
fn fixed_buckets() -> Unit raise {
  for
    (kind, index, register, range, correct, at_index) in [
      (
        "length",
        "fixed_length_index",
        () => lift_fixed_length_index(),
        q(
          (
            #|∀ n : Num,
            #|  3 <= n && n <= 258 →
            #|  fixed_length_index(n) < 29 && FST(length_formula(fixed_length_index(n))) <= n &&
            #|    n - FST(length_formula(fixed_length_index(n))) < EXP(2,
            #|    SND(length_formula(fixed_length_index(n)))) &&
            #|    ((n == 258) == (fixed_length_index(n) == 28))
          ),
        ),
        q(
          (
            #|∀ n : Num,
            #|  3 <= n && n <= 258 →
            #|  fixed_length_index(n) < 29 &&
            #|    EL(fixed_length_index(n), len_base) +
            #|    (n - EL(fixed_length_index(n), len_base)) == n &&
            #|    n - EL(fixed_length_index(n), len_base) < EXP(2,
            #|    EL(fixed_length_index(n), len_extra)) &&
            #|    ((n == 258) == (fixed_length_index(n) == 28))
          ),
        ),
        [q("fixed_length_index(n)")],
      ),
      (
        "distance",
        "fixed_distance_index",
        () => lift_fixed_distance_index(),
        q(
          (
            #|∀ n : Num,
            #|  1 <= n && n <= 32768 →
            #|  fixed_distance_index(n) < 30 &&
            #|    FST(distance_formula(fixed_distance_index(n))) <= n &&
            #|    n - FST(distance_formula(fixed_distance_index(n))) < EXP(2,
            #|    SND(distance_formula(fixed_distance_index(n))))
          ),
        ),
        q(
          (
            #|∀ n : Num,
            #|  1 <= n && n <= 32768 →
            #|  fixed_distance_index(n) < 30 &&
            #|    EL(fixed_distance_index(n), dist_base) +
            #|    (n - EL(fixed_distance_index(n), dist_base)) == n &&
            #|    n - EL(fixed_distance_index(n), dist_base) < EXP(2,
            #|    EL(fixed_distance_index(n), dist_extra))
          ),
        ),
        [q("fixed_distance_index(n)")],
      ),
    ] {
    register()
    let _ = lemma_q(
      index + "_range",
      range,
      seq([
        gz_strip,
        rw([thm(index)]),
        @tactics.repeat_tac(@class.cond_cases_tac),
        rw([thm(kind + "_formula")]),
        store_calc,
        rw([@pair.thm("FST"), @pair.thm("SND")]),
        store_calc,
        rw([@pair.thm("FST"), @pair.thm("SND")]),
        store_calc,
        @int.asm_arith_tac,
      ]),
    )
    let _ = lemma_q(
      index + "_correct",
      correct,
      seq([
        gz_strip,
        mp_at(thm(index + "_range"), [q("n")]),
        arw([]),
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        mp_at(thm(kind + "_formula_correct"), at_index),
        arw([]),
        @tactics.disch_then(t => {
          @tactics.rule_assum_tac(
            @simp.rewrite_rule(ths([t, @pair.thm("FST"), @pair.thm("SND")])),
          )
        }),
        arw([]),
        @int.asm_arith_tac,
      ]),
      kind="theorem",
    )
  }
}

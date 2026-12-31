///|
fn gzip_concat_capacity() -> Unit raise {
  let rr = result_rules()
  let _ = lemma_q(
    "gzip_prepend_success",
    q(
      (
        #|∀ prefix : List[Word[8]], ∀ r : DecodeResult, ∀ out : List[Word[8]], ∀ k : Num,
        #|  gzip_prepend(r, prefix) == Ok(out, k) →
        #|    (∃ rest : List[Word[8]], r == Ok(rest, k) && out == APPEND(prefix, rest))
      ),
    ),
    seq([
      gz_gen,
      gz_case(q("r")),
      rw([thm("gzip_prepend")] + rr),
      @meson.meson_tac(ths([])),
    ]),
  )
  let _ = lemma_q(
    "gzip_prepend_full",
    q(
      (
        #|∀ r : DecodeResult, ∀ prefix : List[Word[8]],
        #|  (gzip_prepend(r, prefix) == OutputFull) == (r == OutputFull)
      ),
    ),
    seq([gz_gen, gz_case(q("r")), rw([thm("gzip_prepend")] + rr)]),
  )
  let _ = lemma_q(
    "gzip_join_success",
    q(
      (
        #|∀ run : (Option[Num], Num) -> DecodeResult, ∀ len : Num, ∀ limit : Option[Num],
        #|  ∀ r : DecodeResult, ∀ out : List[Word[8]], ∀ k : Num,
        #|  gzip_join(r, len, limit, run) == Ok(out, k) →
        #|  (∃ xs : List[Word[8]], ∃ j : Num, r == Ok(xs, j) &&
        #|  (if j ==
        #|  len { out == xs &&
        #|  k == j } else { ∃ rest : List[Word[8]],
        #|  run(gzip_remaining(limit, LENGTH(xs)), j) == Ok(rest, k) &&
        #|  out == APPEND(xs, rest) }))
      ),
    ),
    seq([
      gz_gen,
      gz_case(q("r")),
      rw([thm("gzip_join")] + rr),
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
      @class.cond_cases_tac,
      arw(rr),
      @meson.meson_tac(ths([thm("gzip_prepend_success")])),
    ]),
  )
  let _ = lemma_q(
    "gzip_join_full",
    q(
      (
        #|∀ run : (Option[Num], Num) -> DecodeResult, ∀ len : Num, ∀ limit : Option[Num],
        #|  ∀ r : DecodeResult, gzip_join(r, len, limit, run) == OutputFull →
        #|  r == OutputFull ||
        #|  (∃ xs : List[Word[8]], ∃ j : Num, r == Ok(xs, j) && !(j == len) &&
        #|  run(gzip_remaining(limit, LENGTH(xs)), j) == OutputFull)
      ),
    ),
    seq([
      gz_gen,
      gz_case(q("r")),
      rw([thm("gzip_join")] + rr),
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
      @class.cond_cases_tac,
      arw([thm("gzip_prepend_full")] + rr),
    ]),
  )
  let apply = (name : String) => {
    @tactics.disch_then(t => {
      @tactics.strip_assume_tac(@equal.beta_rule(@drule.match_mp(thm(name))(t)))
    })
  }
  let _ = lemma_q(
    "gzip_walk_capacity",
    q(
      (
        #|∀ n : Num, ∀ input : List[Word[8]], ∀ p : Num, ∀ cap : Num, ∀ out : List[Word[8]],
        #|∀ k : Num,
        #|  gzip_walk(n, NONE, input, p) == Ok(out, k) →
        #|  gzip_walk(n, SOME(cap), input, p) ==
        #|    (if LENGTH(out) <= cap { Ok(out, k) } else { OutputFull })
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([thm("gzip_walk")] + rr),
      gz_gen,
      apply("gzip_join_success"),
      mp_at(thm("gzip_at_capacity"), [
        q("input"),
        q("p"),
        q("cap"),
        q("xs"),
        q("j"),
      ]),
      arw([]),
      @tactics.disch_tac,
      cases_q(q("j == LENGTH(input)")),
      @tactics.first_x_assum(t => {
        guard @logic.head_name(@kernel.concl(t)) == "COND" else {
          return @tactics.no_tac
        }
        seq([@tactics.mp_tac(t), arw([thm("gzip_remaining")]), gz_strip])
      }),
      @logic.subst_vars(),
      @tactics.try_tac(
        @logic.solve(
          seq([arw([]), @class.cond_cases_tac, arw([thm("gzip_join")])]),
        ),
      ),
      have_q(
        q(
          (
            #|gzip_walk(n, SOME(cap - LENGTH(xs)), input, j) ==
            #|  (if LENGTH(rest) <= cap - LENGTH(xs) { Ok(rest, k) } else { OutputFull })
          ),
        ),
        seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])]),
      ),
      arw([@lists.thm("LENGTH_APPEND")]),
      gz_split([thm("gzip_join"), thm("gzip_remaining"), thm("gzip_prepend")]),
      @int.asm_arith_tac,
    ]),
  )
  prim_q(
    "gzip_overflow_path",
    q(
      (
        #|gzip_overflow_path(0, (input : List[Word[8]]), p, cap) == false &&
        #|gzip_overflow_path(SUC(n), input, p, cap) ==
        #| (gzip_member_witness(input, p, cap) ||
        #|  (∃ xs : List[Word[8]], ∃ j : Num, gzip_member_at(SOME(cap), input, p) == Ok(xs, j) &&
        #|   !(j == LENGTH(input)) && gzip_overflow_path(n, input, j, cap - LENGTH(xs))))
      ),
    ),
    doc="Zero or more successful bounded members, followed by a validated raw command crossing the remaining budget.",
  )
  let _ = lemma_q(
    "gzip_walk_full",
    q(
      (
        #|∀ n : Num, ∀ input : List[Word[8]], ∀ p : Num, ∀ cap : Num,
        #|  gzip_walk(n, SOME(cap), input, p) == OutputFull →
        #|  gzip_overflow_path(n, input, p, cap)
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([thm("gzip_walk"), thm("gzip_overflow_path")] + rr),
      gz_gen,
      apply("gzip_join_full"),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              @tactics.disj1_tac,
              @tactics.match_mp_tac(thm("gzip_at_full")),
              arw([]),
            ]),
          ),
          seq([
            @tactics.disj2_tac,
            exists_q(q("xs")),
            exists_q(q("j")),
            arw([]),
            @tactics.first_assum(@tactics.match_mp_tac),
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(ths([thm("gzip_remaining")])),
            ),
            arw([]),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma_q(
    "gzip_concat_capacity",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num, ∀ out : List[Word[8]], ∀ k : Num,
        #|  spec_gzip(input) == Ok(out, k) →
        #|  spec_gzip_into(input, cap) ==
        #|    (if LENGTH(out) <= cap { Ok(out, k) } else { OutputFull })
      ),
    ),
    seq([
      rw([thm("spec_gzip"), thm("spec_gzip_into")]),
      gz_gen,
      @tactics.match_accept_tac(thm("gzip_walk_capacity")),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "gzip_concat_overflow_witness",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num,
        #|  spec_gzip_into(input, cap) == OutputFull →
        #|  gzip_overflow_path(SUC(LENGTH(input)), input, 0, cap)
      ),
    ),
    seq([
      rw([thm("spec_gzip_into")]),
      gz_gen,
      @tactics.match_accept_tac(thm("gzip_walk_full")),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "gzip_concat_append",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num, ∀ xs : List[Word[8]], ∀ j : Num,
        #|∀ ys : List[Word[8]],
        #|  spec_gzip_member_into(input, cap) == Ok(xs, j) && j < LENGTH(input) &&
        #|    gzip_walk(LENGTH(input), SOME(cap - LENGTH(xs)), input, j) ==
        #|    Ok(ys, LENGTH(input)) →
        #|  spec_gzip_into(input, cap) == Ok(APPEND(xs, ys), LENGTH(input))
      ),
    ),
    seq([
      rw([thm("spec_gzip_member_into"), thm("spec_gzip_into"), thm("gzip_walk")]),
      gz_strip,
      have_q(q("!(j == LENGTH(input))"), @int.asm_arith_tac),
      arw([thm("gzip_join"), thm("gzip_remaining"), thm("gzip_prepend")]),
    ]),
    kind="theorem",
  )
}

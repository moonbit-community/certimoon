///|
let gz_gen : @tactics.Tactic = @tactics.repeat_tac(@tactics.gen_tac)

///|
let gz_strip : @tactics.Tactic = @tactics.repeat_tac(@tactics.strip_tac)

///|
fn gz_split(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(ts)]))
}

///|
fn gz_case(result : @quote.Quote) -> @tactics.Tactic raise {
  @quote.with_inst(@ind_types.cases("decodeResult"), [result], t0 => {
    @tactics.struct_cases_tac(t0)
  })
}

///|
fn gzip_progress() -> Unit raise {
  let rr = result_rules()
  let _ = lemma_q(
    "gzip_nul_bounds",
    q(
      (
        #|∀ n : Num, ∀ input : List[Word[8]], ∀ i : Num,
        #|  !(gzip_nul(n, input, i) == 0) →
        #|  i < gzip_nul(n, input, i) && gzip_nul(n, input, i) <= i + n
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([thm("gzip_nul")]),
      gz_gen,
      @class.cond_cases_tac,
      arw([]),
      gz_strip,
      @tactics.try_tac(
        seq([
          @tactics.first_x_assum(t => mp_at(t, [q("input"), q("i + 1")])),
          arw([]),
          gz_strip,
        ]),
      ),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "gzip_fixed_bounds",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num,
        #|  (gzip_fixed(input, p) == 0 || p + 10 <= gzip_fixed(input, p) &&
        #|    gzip_fixed(input, p) <= LENGTH(input))
      ),
    ),
    seq([gz_gen, rw([thm("gzip_fixed")]), gz_split([]), @int.asm_arith_tac]),
  )
  let _ = lemma_q(
    "gzip_string_bounds",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ i : Num, ∀ mask : Num,
        #|  (i == 0 || p + 10 <= i && i <= LENGTH(input)) →
        #|  (gzip_string(input, p, i, mask) == 0 ||
        #|    p + 10 <= gzip_string(input, p, i, mask) &&
        #|    gzip_string(input, p, i, mask) <= LENGTH(input))
      ),
    ),
    seq([
      gz_gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      arw([thm("gzip_string")]),
      have_q(q("!(i == 0)"), @int.asm_arith_tac),
      arw([]),
      @class.cond_cases_tac,
      arw([]),
      mp_at(thm("gzip_nul_bounds"), [q("LENGTH(input) - i"), q("input"), q("i")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "gzip_comment_bounds",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num,
        #|  (gzip_comment(input, p) == 0 || p + 10 <= gzip_comment(input, p) &&
        #|    gzip_comment(input, p) <= LENGTH(input))
      ),
    ),
    seq([
      gz_gen,
      rw([thm("gzip_comment"), thm("gzip_name")]),
      @tactics.match_mp_tac(thm("gzip_string_bounds")),
      @tactics.match_mp_tac(thm("gzip_string_bounds")),
      @tactics.match_accept_tac(thm("gzip_fixed_bounds")),
    ]),
  )
  let _ = lemma_q(
    "gzip_header_cases",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num,
        #|  gzip_parse_header(input, p) == Invalid ||
        #|    gzip_parse_header(input, p) == ChecksumMismatch ||
        #|    (∃ h : Num, gzip_parse_header(input, p) == Ok(NIL, h) && p + 10 <= h &&
        #|    h <= LENGTH(input))
      ),
    ),
    seq([
      gz_gen,
      mp_at(thm("gzip_comment_bounds"), [q("input"), q("p")]),
      rw([thm("gzip_parse_header"), thm("gzip_checked")]),
      gz_split(rr),
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "gzip_walk_progress",
    q(
      (
        #|∀ n : Num, ∀ limit : Option[Num], ∀ window : Num, ∀ input : List[Word[8]],
        #|∀ s : ZState, ∀ out : List[Word[8]], ∀ k : Num,
        #|  walk(n, limit, window, input, s) == Ok(out, k) →
        #|  cursor(s) < k
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([thm("walk")] + rr),
      gz_gen,
      command_cases(),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("advances")]))),
      @logic.split_conjs(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.try_tac(
        @tactics.first_x_assum(ih => {
          @tactics.first_assum(h => @tactics.mp_tac(@drule.match_mp(ih)(h)))
        }),
      ),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "gzip_raw_progress",
    q(
      (
        #|∀ limit : Option[Num], ∀ input : List[Word[8]], ∀ p : Num, ∀ out : List[Word[8]],
        #|∀ i : Num,
        #|  finish_flate(inflate_raw(limit, 32768, input, 8 * p)) == Ok(out, i) →
        #|  p < i
      ),
    ),
    seq([
      gz_gen,
      have_q(
        q(
          (
            #|∀ r : DecodeResult,
            #|  finish_flate(r) == Ok(out, i) → (∃ k : Num, r == Ok(out, k) && i == DIV(k + 7, 8))
          ),
        ),
        seq([
          gz_gen,
          gz_case(q("r")),
          rw([thm("finish_flate")] + rr),
          @meson.meson_tac(ths([])),
        ]),
      ),
      rw([thm("inflate_raw")]),
      @tactics.disch_then(t => {
        @tactics.first_assum(h => {
          @tactics.strip_assume_tac(@drule.match_mp(h)(t))
        })
      }),
      @tactics.first_assum(t => {
        @tactics.mp_tac(@drule.match_mp(thm("gzip_walk_progress"))(t))
      }),
      rw([thm("initial_state"), thm("cursor")]),
      mp_at(@arith.thm("DIVISION"), [q("k + 7"), q("8")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "gzip_finish_success",
    q(
      (
        #|∀ r : DecodeResult, ∀ input : List[Word[8]], ∀ out : List[Word[8]], ∀ k : Num,
        #|  gzip_finish(r, input) == Ok(out, k) →
        #|    (∃ i : Num, r == Ok(out, i) && k == i + 8 && k <= LENGTH(input))
      ),
    ),
    seq([
      gz_gen,
      gz_case(q("r")),
      rw([thm("gzip_finish"), thm("gzip_trailer")] + rr),
      gz_split(rr),
      gz_strip,
      @logic.subst_vars(),
      arw(rr),
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
      arw([]),
    ]),
  )
  let _ = lemma_q(
    "gzip_member_progress",
    q(
      (
        #|∀ limit : Option[Num], ∀ input : List[Word[8]], ∀ p : Num, ∀ out : List[Word[8]],
        #|∀ k : Num,
        #|  gzip_member_at(limit, input, p) == Ok(out, k) →
        #|  p + 19 <= k && k <= LENGTH(input)
      ),
    ),
    seq([
      gz_gen,
      mp_at(thm("gzip_header_cases"), [q("input"), q("p")]),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      arw([thm("gzip_member_at"), thm("gzip_body")] + rr),
      @tactics.disch_then(t => {
        @tactics.strip_assume_tac(
          @drule.match_mp(thm("gzip_finish_success"))(t),
        )
      }),
      @tactics.first_assum(t => {
        @tactics.mp_tac(@drule.match_mp(thm("gzip_raw_progress"))(t))
      }),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "gzip_member_min_length",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num, ∀ out : List[Word[8]], ∀ k : Num,
        #|  spec_gzip_member_into(input, cap) == Ok(out, k) →
        #|  19 <= k && k <= LENGTH(input)
      ),
    ),
    seq([
      rw([thm("spec_gzip_member_into")]),
      gz_gen,
      @tactics.disch_then(t => {
        @tactics.mp_tac(@drule.match_mp(thm("gzip_member_progress"))(t))
      }),
      @int.arith_tac,
    ]),
    kind="theorem",
  )
}

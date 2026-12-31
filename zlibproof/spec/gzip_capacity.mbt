///|
fn gzip_capacity() -> Unit raise {
  let check = thm("capacity_agrees")
  let rr = result_rules()
  let full = lemma_q(
    "gzip_finish_full",
    q(
      (
        #|∀ r : DecodeResult, ∀ input : List[Word[8]],
        #|  (gzip_finish(r, input) == OutputFull) == (r == OutputFull)
      ),
    ),
    seq([
      gz_gen,
      gz_case(q("r")),
      rw([thm("gzip_finish"), thm("gzip_trailer")] + rr),
      gz_split(rr),
    ]),
  )
  let _ = lemma_q(
    "gzip_finish_capacity",
    q(
      (
        #|∀ cap : Num, ∀ witness : Bool, ∀ a : DecodeResult, ∀ b : DecodeResult,
        #|∀ input : List[Word[8]],
        #|  capacity_agrees(cap, witness, a, b) →
        #|  capacity_agrees(cap, witness, gzip_finish(a, input), gzip_finish(b, input))
      ),
    ),
    seq([
      gz_gen,
      rw([check, full]),
      @class.cond_cases_tac,
      arw([]),
      gz_strip,
      @logic.subst_vars(),
      arw([]),
      @meson.asm_meson_tac(ths([thm("gzip_finish_success")])),
    ]),
  )
  def_q(
    "gzip_member_witness",
    q(
      (
        #|gzip_member_witness(input, p, cap) ==
        #|  (∃ h : Num, gzip_parse_header(input, p) == Ok(NIL, h) &&
        #|  overflow_witness(32768, input, 8 * h, cap))
      ),
    ),
  )
  let _ = lemma_q(
    "gzip_member_agrees",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ cap : Num,
        #|  capacity_agrees(cap, gzip_member_witness(input, p, cap),
        #|    gzip_member_at(NONE, input, p), gzip_member_at(SOME(cap), input, p))
      ),
    ),
    seq([
      gz_gen,
      mp_at(thm("gzip_header_cases"), [q("input"), q("p")]),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      arw(
        [thm("gzip_member_at"), thm("gzip_body"), thm("gzip_member_witness")] +
        rr,
      ),
      @tactics.first(
        @list.List([
          @logic.solve(rw([check] + rr)),
          seq([
            @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
            @tactics.match_mp_tac(thm("gzip_finish_capacity")),
            @tactics.match_mp_tac(thm("flate_finish_capacity")),
            @tactics.match_accept_tac(thm("inflate_capacity")),
          ]),
        ]),
      ),
    ]),
  )
  let intro = seq([
    gz_gen,
    @tactics.disch_tac,
    mp_at(thm("gzip_member_agrees"), [q("input"), q("p"), q("cap")]),
  ])
  let _ = lemma_q(
    "gzip_at_capacity",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ cap : Num, ∀ out : List[Word[8]], ∀ k : Num,
        #|  gzip_member_at(NONE, input, p) == Ok(out, k) →
        #|  gzip_member_at(SOME(cap), input, p) ==
        #|    (if LENGTH(out) <= cap { Ok(out, k) } else { OutputFull })
      ),
    ),
    seq([
      intro,
      rw([check]),
      @class.cond_cases_tac,
      arw([]),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      cases_q(q("LENGTH(out) <= cap")),
      arw([]),
      @meson.asm_meson_tac(ths([@arith.thm("NOT_LE")])),
    ]),
  )
  let _ = lemma_q(
    "gzip_at_success",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ cap : Num, ∀ out : List[Word[8]], ∀ k : Num,
        #|  gzip_member_at(SOME(cap), input, p) == Ok(out, k) →
        #|  gzip_member_at(NONE, input, p) == Ok(out, k) && LENGTH(out) <= cap
      ),
    ),
    seq([intro, arw([check] + rr), @meson.meson_tac(ths([]))]),
  )
  let _ = lemma_q(
    "gzip_at_full",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ cap : Num,
        #|  gzip_member_at(SOME(cap), input, p) == OutputFull →
        #|  gzip_member_witness(input, p, cap)
      ),
    ),
    seq([intro, arw([check]), @meson.meson_tac(ths([]))]),
  )
  let _ = lemma_q(
    "gzip_member_capacity",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num, ∀ out : List[Word[8]], ∀ k : Num,
        #|  spec_gzip_member(input) == Ok(out, k) →
        #|  spec_gzip_member_into(input, cap) ==
        #|    (if LENGTH(out) <= cap { Ok(out, k) } else { OutputFull })
      ),
    ),
    seq([
      rw([thm("spec_gzip_member"), thm("spec_gzip_member_into")]),
      gz_gen,
      @tactics.match_accept_tac(thm("gzip_at_capacity")),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "gzip_member_overflow_witness",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num,
        #|  spec_gzip_member_into(input, cap) == OutputFull →
        #|  gzip_member_witness(input, 0, cap)
      ),
    ),
    seq([
      rw([thm("spec_gzip_member_into")]),
      gz_gen,
      @tactics.match_accept_tac(thm("gzip_at_full")),
    ]),
    kind="theorem",
  )
  gzip_concat_capacity()
}

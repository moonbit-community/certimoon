///|
fn define_flate() -> Unit raise {
  lift_finish_flate()
  def_q(
    "spec_flate_prefix",
    q(
      "spec_flate_prefix(input) == finish_flate(inflate_raw(NONE, 32768, input, 0))",
    ),
  )
  def_q(
    "spec_flate_into",
    q(
      (
        #|spec_flate_into(input, cap) == finish_flate(inflate_raw(SOME(cap), 32768, input, 0))
      ),
    ),
    doc="Decode one RFC 1951 stream. A partial last byte counts as consumed. Any following bytes are left to the caller.",
  )
  def_q(
    "spec_flate_dict_prefix",
    q(
      (
        #|spec_flate_dict_prefix(dict, input) ==
        #|  finish_flate(inflate_raw_seeded(dict, NONE, 32768, input, 0))
      ),
    ),
  )
  def_q(
    "spec_flate_dict_into",
    q(
      (
        #|spec_flate_dict_into(dict, input, cap) ==
        #|  finish_flate(inflate_raw_seeded(dict, SOME(cap), 32768, input, 0))
      ),
    ),
  )
  let _ = lemma_q(
    "spec_flate_dict_empty",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num,
        #|  spec_flate_dict_into(NIL, input, cap) == spec_flate_into(input, cap)
      ),
    ),
    rw(
      ["spec_flate_dict_into", "spec_flate_into", "inflate_raw_seeded_empty"].map(
        thm,
      ),
    ),
    kind="theorem",
  )
}

///|
fn prove_flate_capacity() -> Unit raise {
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let cases = seq([
    gen,
    @quote.with_inst(@ind_types.cases("decodeResult"), [q("r")], t0 => {
      @tactics.struct_cases_tac(t0)
    }),
    rw([thm("finish_flate")] + result_rules()),
  ])
  let full = lemma_q(
    "flate_full",
    q(
      "∀ r : DecodeResult, (finish_flate(r) == OutputFull) == (r == OutputFull)",
    ),
    cases,
  )
  let ok = lemma_q(
    "flate_success",
    q(
      (
        #|∀ r : DecodeResult, ∀ out : List[Word[8]], ∀ k : Num,
        #|  finish_flate(r) == Ok(out, k) → (∃ p : Num, r == Ok(out, p))
      ),
    ),
    seq([cases, @meson.meson_tac(ths([]))]),
  )
  let check = thm("capacity_agrees")
  let finish = lemma_q(
    "flate_finish_capacity",
    q(
      (
        #|∀ cap : Num, ∀ witness : Bool, ∀ a : DecodeResult, ∀ b : DecodeResult,
        #|  capacity_agrees(cap, witness, a, b) →
        #|  capacity_agrees(cap, witness, finish_flate(a), finish_flate(b))
      ),
    ),
    seq([
      gen,
      rw([check, full]),
      @class.cond_cases_tac,
      arw([]),
      @tactics.repeat_tac(@tactics.strip_tac),
      @logic.subst_vars(),
      arw([]),
      @meson.asm_meson_tac(ths([ok])),
    ]),
  )
  let _ = lemma_q(
    "flate_agrees",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num,
        #|  capacity_agrees(cap, overflow_witness(32768, input, 0, cap),
        #|    spec_flate_prefix(input), spec_flate_into(input, cap))
      ),
    ),
    seq([
      gen,
      rw([thm("spec_flate_prefix"), thm("spec_flate_into")]),
      @tactics.match_mp_tac(finish),
      @tactics.match_accept_tac(thm("inflate_capacity")),
    ]),
  )
  let agree = mp_at(thm("flate_agrees"), [q("input"), q("cap")])
  let intro = seq([gen, @tactics.disch_tac, agree])
  let _ = lemma_q(
    "flate_capacity",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num, ∀ out : List[Word[8]], ∀ k : Num,
        #|  spec_flate_prefix(input) == Ok(out, k) →
        #|  spec_flate_into(input, cap) ==
        #|    (if LENGTH(out) <= cap { Ok(out, k) } else { OutputFull })
      ),
    ),
    seq([
      intro,
      rw([check]),
      @class.cond_cases_tac,
      arw([]),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      cases_q(q("LENGTH(out) <= cap")),
      arw([]),
      @meson.asm_meson_tac(ths([@arith.thm("NOT_LE")])),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "flate_converse_success",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num, ∀ out : List[Word[8]], ∀ k : Num,
        #|  spec_flate_into(input, cap) == Ok(out, k) →
        #|  spec_flate_prefix(input) == Ok(out, k) && LENGTH(out) <= cap
      ),
    ),
    seq([intro, arw([check] + result_rules()), @meson.meson_tac(ths([]))]),
    kind="theorem",
  )
  let _ = lemma_q(
    "flate_invalid_sound",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num,
        #|  spec_flate_into(input, cap) == Invalid →
        #|  spec_flate_prefix(input) == Invalid
      ),
    ),
    seq([intro, arw([check] + result_rules())]),
    kind="theorem",
  )
  let _ = lemma_q(
    "flate_overflow_witness",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num,
        #|  spec_flate_into(input, cap) == OutputFull →
        #|  overflow_witness(32768, input, 0, cap)
      ),
    ),
    seq([intro, arw([check]), @meson.meson_tac(ths([]))]),
    kind="theorem",
  )
  prove_flate_dict_capacity()
}

///|
fn prove_flate_dict_capacity() -> Unit raise {
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let check = thm("capacity_agrees")
  let finish = thm("flate_finish_capacity")
  let _ = lemma_q(
    "flate_dict_agrees",
    q(
      (
        #|∀ dict : List[Word[8]], ∀ input : List[Word[8]], ∀ cap : Num,
        #|  capacity_agrees(cap, seed_overflow_witness(dict, 32768, input, 0, cap),
        #|    spec_flate_dict_prefix(dict, input), spec_flate_dict_into(dict, input, cap))
      ),
    ),
    seq([
      gen,
      rw([thm("spec_flate_dict_prefix"), thm("spec_flate_dict_into")]),
      @tactics.match_mp_tac(finish),
      @tactics.match_accept_tac(thm("seed_inflate_capacity")),
    ]),
  )
  let agree = mp_at(thm("flate_dict_agrees"), [q("dict"), q("input"), q("cap")])
  let intro = seq([gen, @tactics.disch_tac, agree])
  let _ = lemma_q(
    "flate_dict_capacity",
    q(
      (
        #|∀ dict : List[Word[8]], ∀ input : List[Word[8]], ∀ cap : Num,
        #|∀ out : List[Word[8]], ∀ k : Num,
        #|  spec_flate_dict_prefix(dict, input) == Ok(out, k) →
        #|  spec_flate_dict_into(dict, input, cap) ==
        #|    (if LENGTH(out) <= cap { Ok(out, k) } else { OutputFull })
      ),
    ),
    seq([
      intro,
      rw([check]),
      @class.cond_cases_tac,
      arw([]),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      cases_q(q("LENGTH(out) <= cap")),
      arw([]),
      @meson.asm_meson_tac(ths([@arith.thm("NOT_LE")])),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "flate_dict_converse_success",
    q(
      (
        #|∀ dict : List[Word[8]], ∀ input : List[Word[8]], ∀ cap : Num,
        #|∀ out : List[Word[8]], ∀ k : Num,
        #|  spec_flate_dict_into(dict, input, cap) == Ok(out, k) →
        #|  spec_flate_dict_prefix(dict, input) == Ok(out, k) && LENGTH(out) <= cap
      ),
    ),
    seq([intro, arw([check] + result_rules()), @meson.meson_tac(ths([]))]),
    kind="theorem",
  )
  let _ = lemma_q(
    "flate_dict_invalid_sound",
    q(
      (
        #|∀ dict : List[Word[8]], ∀ input : List[Word[8]], ∀ cap : Num,
        #|  spec_flate_dict_into(dict, input, cap) == Invalid →
        #|  spec_flate_dict_prefix(dict, input) == Invalid
      ),
    ),
    seq([intro, arw([check] + result_rules())]),
    kind="theorem",
  )
  let _ = lemma_q(
    "flate_dict_overflow_witness",
    q(
      (
        #|∀ dict : List[Word[8]], ∀ input : List[Word[8]], ∀ cap : Num,
        #|  spec_flate_dict_into(dict, input, cap) == OutputFull →
        #|  seed_overflow_witness(dict, 32768, input, 0, cap)
      ),
    ),
    seq([intro, arw([check]), @meson.meson_tac(ths([]))]),
    kind="theorem",
  )
}

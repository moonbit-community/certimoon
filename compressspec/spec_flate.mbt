///|
fn define_flate() -> Unit raise {
  prim(
    "finish_flate",
    (
      #|finish_flate(Ok(out,p)) == Ok(out,DIV(p+7,8)) &&
      #|finish_flate(Invalid) == Invalid &&
      #|finish_flate(OutputFull) == OutputFull &&
      #|finish_flate(UnsupportedDictionary) == Invalid &&
      #|finish_flate(Exhausted) == Invalid &&
      #|finish_flate(NeedDictionary(id)) == Invalid &&
      #|finish_flate(WrongDictionary(id)) == Invalid &&
      #|finish_flate(ChecksumMismatch) == Invalid
    ),
    on="decodeResult",
  )
  def(
    "spec_flate_prefix",
    "spec_flate_prefix(input) == finish_flate(inflate_raw(NONE,32768,input,0))",
  )
  def(
    "spec_flate_into",
    "spec_flate_into(input,cap) == finish_flate(inflate_raw(SOME(cap),32768,input,0))",
    doc="Decode one RFC 1951 stream. A partial last byte counts as consumed. Any following bytes are left to the caller.",
  )
  def("spec_flate_dict_prefix",
    "spec_flate_dict_prefix(dict,input) == finish_flate(inflate_raw_seeded(dict,NONE,32768,input,0))")
  def("spec_flate_dict_into",
    "spec_flate_dict_into(dict,input,cap) == finish_flate(inflate_raw_seeded(dict,SOME(cap),32768,input,0))")
  let _ = lemma(
    "spec_flate_dict_empty",
    "∀ input : \{bs}, ∀ cap : Num, spec_flate_dict_into(NIL,input,cap) == spec_flate_into(input,cap)",
    rw(["spec_flate_dict_into","spec_flate_into","inflate_raw_seeded_empty"].map(thm)),
    kind="theorem",
  )
}

///|
fn prove_flate_capacity() -> Unit raise {
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let cases = seq([
    gen,
    @tactics.struct_cases_tac(
      @bool.spec(tm("(r : DecodeResult)"), @ind_types.cases("decodeResult")),
    ),
    rw([thm("finish_flate")] + result_rules()),
  ])
  let full = lemma(
    "flate_full",
    "∀ r : DecodeResult, (finish_flate(r) == OutputFull) == (r == OutputFull)",
    cases,
  )
  let ok = lemma(
    "flate_success",
    "∀ r : DecodeResult, ∀ out : \{bs}, ∀ k : Num, finish_flate(r) == Ok(out,k) → (∃ p : Num, r == Ok(out,p))",
    seq([cases, @meson.meson_tac(ths([]))]),
  )
  let check = thm("capacity_agrees")
  let finish = lemma(
    "flate_finish_capacity",
    "∀ cap : Num, ∀ witness : Bool, ∀ a : DecodeResult, ∀ b : DecodeResult, capacity_agrees(cap,witness,a,b) → capacity_agrees(cap,witness,finish_flate(a),finish_flate(b))",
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
  let vars = "∀ input : \{bs}, ∀ cap : Num, "
  let witness = "overflow_witness(32768,input,0,cap)"
  let _ = lemma(
    "flate_agrees",
    vars + "capacity_agrees(cap,\{witness},spec_flate_prefix(input),spec_flate_into(input,cap))",
    seq([
      gen,
      rw([thm("spec_flate_prefix"), thm("spec_flate_into")]),
      @tactics.match_mp_tac(finish),
      @tactics.match_accept_tac(thm("inflate_capacity")),
    ]),
  )
  let success = vars + "∀ out : \{bs}, ∀ k : Num, "
  let agree = at("flate_agrees", ["(input : \{bs})", "(cap : Num)"])
  let intro = seq([gen, @tactics.disch_tac, @tactics.mp_tac(agree)])
  let _ = lemma(
    "flate_capacity",
    success +
    "spec_flate_prefix(input) == Ok(out, k) → spec_flate_into(input, cap) == (if LENGTH(out) <= cap { Ok(out, k) } else { OutputFull })",
    seq([
      intro,
      rw([check]),
      @class.cond_cases_tac,
      arw([]),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @class.asm_cases_tac(tm("LENGTH((out : \{bs})) <= (cap : Num)")),
      arw([]),
      @meson.asm_meson_tac(ths([@arith.thm("NOT_LE")])),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "flate_converse_success",
    success +
    "spec_flate_into(input, cap) == Ok(out, k) → spec_flate_prefix(input) == Ok(out, k) && LENGTH(out) <= cap",
    seq([intro, arw([check] + result_rules()), @meson.meson_tac(ths([]))]),
    kind="theorem",
  )
  let _ = lemma(
    "flate_invalid_sound",
    vars +
    "spec_flate_into(input, cap) == Invalid → spec_flate_prefix(input) == Invalid",
    seq([intro, arw([check] + result_rules())]),
    kind="theorem",
  )
  let _ = lemma(
    "flate_overflow_witness",
    vars + "spec_flate_into(input, cap) == OutputFull → \{witness}",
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
  let vars = "∀ dict : \{bs}, ∀ input : \{bs}, ∀ cap : Num, "
  let witness = "seed_overflow_witness(dict,32768,input,0,cap)"
  let _ = lemma(
    "flate_dict_agrees",
    vars + "capacity_agrees(cap,\{witness},spec_flate_dict_prefix(dict,input),spec_flate_dict_into(dict,input,cap))",
    seq([
      gen,
      rw([thm("spec_flate_dict_prefix"), thm("spec_flate_dict_into")]),
      @tactics.match_mp_tac(finish),
      @tactics.match_accept_tac(thm("seed_inflate_capacity")),
    ]),
  )
  let success = vars + "∀ out : \{bs}, ∀ k : Num, "
  let agree = at("flate_dict_agrees", ["(dict : \{bs})", "(input : \{bs})", "(cap : Num)"])
  let intro = seq([gen, @tactics.disch_tac, @tactics.mp_tac(agree)])
  let _ = lemma(
    "flate_dict_capacity",
    success +
    "spec_flate_dict_prefix(dict,input) == Ok(out, k) → spec_flate_dict_into(dict,input, cap) == (if LENGTH(out) <= cap { Ok(out, k) } else { OutputFull })",
    seq([
      intro,
      rw([check]),
      @class.cond_cases_tac,
      arw([]),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @class.asm_cases_tac(tm("LENGTH((out : \{bs})) <= (cap : Num)")),
      arw([]),
      @meson.asm_meson_tac(ths([@arith.thm("NOT_LE")])),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "flate_dict_converse_success",
    success +
    "spec_flate_dict_into(dict,input, cap) == Ok(out, k) → spec_flate_dict_prefix(dict,input) == Ok(out, k) && LENGTH(out) <= cap",
    seq([intro, arw([check] + result_rules()), @meson.meson_tac(ths([]))]),
    kind="theorem",
  )
  let _ = lemma(
    "flate_dict_invalid_sound",
    vars +
    "spec_flate_dict_into(dict,input, cap) == Invalid → spec_flate_dict_prefix(dict,input) == Invalid",
    seq([intro, arw([check] + result_rules())]),
    kind="theorem",
  )
  let _ = lemma(
    "flate_dict_overflow_witness",
    vars + "spec_flate_dict_into(dict,input, cap) == OutputFull → \{witness}",
    seq([intro, arw([check]), @meson.meson_tac(ths([]))]),
    kind="theorem",
  )
}

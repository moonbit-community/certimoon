// A witness is a reachable, validated command crossing the capacity.
// Reachability uses only unlimited steps, restricted to prefixes that fit.
// This includes overflow before a later syntax or checksum error.

///|
let stream_vars : String = "∀ window : Num, ∀ input : List[Word[8]], ∀ start : Num, ∀ cap : Num, "

///|
fn define_witness() -> Unit raise {
  def(
    "prefix_reaches",
    (
      $|prefix_reaches((window : Num), (input : \{bs}), start, cap, t) ==
      #|  (∀ pred : (ZState) -> Bool, pred(initial_state(start)) &&
      #|    (∀ u : ZState, ∀ v : ZState, pred(u) && step(NONE, window, input, u) == Next(v) &&
      #|       produced(v) <= cap → pred(v)) → pred(t))
    ),
    doc="The least set containing the initial state and closed under every unbounded Next whose output still fits.",
  )
  def(
    "overflow_witness",
    (
      #|overflow_witness(window, input, start, cap) ==
      #|  (∃ u : ZState, ∃ v : ZState, prefix_reaches(window, input, start, cap, u) &&
      #|    produced(u) <= cap && SND(command(window, input, u)) == v &&
      #|    advances(input, u, v) && cap < produced(v))
    ),
  )
  let _ = lemma(
    "prefix_reaches_start",
    stream_vars +
    "prefix_reaches(window, input, start, cap, initial_state(start))",
    seq([
      rw([@logic.thm("prefix_reaches")]),
      @tactics.repeat_tac(@tactics.strip_tac),
      arw([]),
    ]),
  )
  let _ = lemma(
    "prefix_reaches_next",
    stream_vars +
    "∀ s : ZState, ∀ t : ZState, prefix_reaches(window, input, start, cap, s) && step(NONE, window, input, s) == Next(t) && produced(t) <= cap → prefix_reaches(window, input, start, cap, t)",
    seq([
      rw([@logic.thm("prefix_reaches")]),
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.first_assum(@tactics.match_mp_tac),
      @tactics.exists_tac(tm("(s : ZState)")),
      arw([]),
      @tactics.first_assum(th => {
        @tactics.match_mp_tac(@bool.spec(tm("(pred : (ZState) -> Bool)"), th))
      }),
      arw([]),
    ]),
  )
  def(
    "capacity_agrees",
    (
      #|capacity_agrees(cap, witness, unbounded, limited) ==
      #|  (if limited == OutputFull {
      $|     witness && (∀ out : \{bs}, ∀ k : Num, unbounded == Ok(out, k) → cap < LENGTH(out))
      #|   } else {
      $|     unbounded == limited && (∀ out : \{bs}, ∀ k : Num, limited == Ok(out, k) → LENGTH(out) <= cap)
      #|   })
    ),
  )
}

///|
fn prove_walk_capacity() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let t = "SND(command((window : Num), (input : \{bs}), (s : ZState)))"
  let s = tm("(s : ZState)")
  let check = @logic.thm("capacity_agrees")
  let commit = ["step", "commit_command", "within_limit"].map(@logic.thm)
  let _ = lemma(
    "walk_capacity",
    "∀ n : Num, " +
    stream_vars +
    "∀ s : ZState, prefix_reaches(window, input, start, cap, s) && produced(s) <= cap → capacity_agrees(cap, overflow_witness(window, input, start, cap), walk(n, NONE, window, input, s), walk(n, SOME(cap), window, input, s))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([@logic.thm("walk"), check] + result_rules()),
        seq([
          strip,
          rw([@logic.thm("walk")]),
          command_cases(),
          @tactics.first(
            @list.List([
              // A continuation under both limits. Extend the reachable prefix.
              @logic.solve(
                seq([
                  @tactics.first_assum(@tactics.match_mp_tac),
                  arw([]),
                  @tactics.match_mp_tac(@logic.thm("prefix_reaches_next")),
                  @tactics.exists_tac(s),
                  arw(commit),
                ]),
              ),
              // An invalid, final, or overflowing command.
              seq([
                rw([check] + result_rules()),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.first(
                  @list.List([
                    @logic.solve(
                      seq([
                        rw([@logic.thm("overflow_witness")]),
                        @tactics.exists_tac(s),
                        @tactics.exists_tac(tm(t)),
                        arw([]),
                        @int.asm_arith_tac,
                      ]),
                    ),
                    @logic.solve(
                      seq([
                        strip,
                        @logic.subst_vars(),
                        rw([
                          @lists.thm("LENGTH_REVERSE"),
                          @equal.gsym(@logic.thm("produced")),
                        ]),
                        @int.asm_arith_tac,
                      ]),
                    ),
                    seq([
                      strip,
                      @tactics.first_assum(h => {
                        @tactics.mp_tac(
                          @drule.match_mp(@logic.thm("walk_output_length"))(h),
                        )
                      }),
                      @int.asm_arith_tac,
                    ]),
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
    "inflate_capacity",
    stream_vars +
    "capacity_agrees(cap, overflow_witness(window, input, start, cap), inflate_raw(NONE, window, input, start), inflate_raw(SOME(cap), window, input, start))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      rw([@logic.thm("inflate_raw")]),
      @tactics.match_mp_tac(@logic.thm("walk_capacity")),
      rw([
        @logic.thm("prefix_reaches_start"),
        @logic.thm("produced"),
        @logic.thm("initial_state"),
        @logic.thm("history"),
        @lists.thm("LENGTH"),
        @arith.thm("LE_0"),
      ]),
    ]),
  )
}

///|
fn prove_member_capacity() -> Unit raise {
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let checks = [@logic.thm("finish_member"), @logic.thm("check_trailer")] +
    result_rules()
  let cases = seq([
    gen,
    @tactics.struct_cases_tac(
      @bool.spec(tm("(r : DecodeResult)"), @ind_types.cases("decodeResult")),
    ),
    rw(checks),
    @tactics.try_tac(seq([@class.cond_cases_tac, arw(checks)])),
  ])
  let full = lemma(
    "finish_full",
    "∀ r : DecodeResult, ∀ input : \{bs}, (finish_member(r, input) == OutputFull) == (r == OutputFull)",
    cases,
  )
  let ok = lemma(
    "finish_success",
    "∀ r : DecodeResult, ∀ input : \{bs}, ∀ out : \{bs}, ∀ k : Num, finish_member(r, input) == Ok(out, k) → (∃ p : Num, r == Ok(out, p))",
    seq([cases, @meson.meson_tac(ths([]))]),
  )
  let check = @logic.thm("capacity_agrees")
  let _ = lemma(
    "finish_capacity",
    "∀ cap : Num, ∀ witness : Bool, ∀ a : DecodeResult, ∀ b : DecodeResult, ∀ input : \{bs}, capacity_agrees(cap, witness, a, b) → capacity_agrees(cap, witness, finish_member(a, input), finish_member(b, input))",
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
  let witness = "zheader_valid(input) && !has_dictionary(input) && overflow_witness(zwindow(input), input, 16, cap)"
  let _ = lemma(
    "decode_agrees",
    vars +
    "capacity_agrees(cap, \{witness}, spec_decode_prefix(input), spec_decode_into(input, cap))",
    seq([
      gen,
      rw(["spec_decode_prefix", "spec_decode_into", "decode"].map(@logic.thm)),
      @class.asm_cases_tac(tm("zheader_valid((input : \{bs}))")),
      @class.asm_cases_tac(tm("has_dictionary((input : \{bs}))")),
      arw([]),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              @tactics.match_mp_tac(@logic.thm("finish_capacity")),
              @tactics.match_accept_tac(@logic.thm("inflate_capacity")),
            ]),
          ),
          rw([check] + result_rules()),
        ]),
      ),
    ]),
  )
  let success = vars + "∀ out : \{bs}, ∀ k : Num, "
  let agree = at("decode_agrees", ["(input : \{bs})", "(cap : Num)"])
  let intro = seq([gen, @tactics.disch_tac, @tactics.mp_tac(agree)])
  let _ = lemma(
    "decode_capacity",
    success +
    "spec_decode_prefix(input) == Ok(out, k) → spec_decode_into(input, cap) == (if LENGTH(out) <= cap { Ok(out, k) } else { OutputFull })",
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
    "decode_converse_success",
    success +
    "spec_decode_into(input, cap) == Ok(out, k) → spec_decode_prefix(input) == Ok(out, k) && LENGTH(out) <= cap",
    seq([intro, arw([check] + result_rules()), @meson.meson_tac(ths([]))]),
    kind="theorem",
  )
  let _ = lemma(
    "bounded_invalid_sound",
    vars +
    "spec_decode_into(input, cap) == Invalid → spec_decode_prefix(input) == Invalid",
    seq([intro, arw([check] + result_rules())]),
    kind="theorem",
  )
  let _ = lemma(
    "decode_overflow_witness",
    vars + "spec_decode_into(input, cap) == OutputFull → \{witness}",
    seq([intro, arw([check]), @meson.meson_tac(ths([]))]),
    kind="theorem",
  )
}

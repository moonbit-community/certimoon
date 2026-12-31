///|
fn result_rules() -> Array[@kernel.Thm] raise {
  let dist = @ind_types.distinctness("decodeResult")
  [dist, @equal.gsym(dist), @ind_types.injectivity("decodeResult")]
}

///|
/// Split only on the commit checks. The proof is independent of the
/// Huffman decoder and of how many bytes a single command can produce.
fn command_cases(step~ : String = "step") -> @tactics.Tactic raise {
  let rws = result_rules() +
    [@logic.thm("resume_walk"), @logic.thm("within_limit")]
  seq([
    rw([@logic.thm(step), @logic.thm("commit_command")] + rws),
    @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(rws)])),
  ])
}

///|
fn prove_progress() -> Unit raise {
  let dist = @ind_types.distinctness("stepResult")
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let progress = @logic.thm("advances")
  let _ = lemma_q(
    "step_progress",
    q(
      (
        #|∀ limit : Option[Num], ∀ window : Num, ∀ input : List[Word[8]], ∀ s : ZState,
        #|∀ t : ZState,
        #|  step(limit, window, input, s) == Next(t) →
        #|  cursor(s) < cursor(t) && cursor(t) <= 8 * LENGTH(input)
      ),
    ),
    seq([
      gen,
      command_cases(),
      rw([dist, @equal.gsym(dist), @ind_types.injectivity("stepResult")]),
      @tactics.disch_tac,
      @logic.subst_vars(),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([progress]))),
      @logic.split_conjs(),
      arw([]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "walk_enough_fuel",
    q(
      (
        #|∀ n : Num, ∀ limit : Option[Num], ∀ window : Num, ∀ input : List[Word[8]],
        #|∀ s : ZState,
        #|  8 * LENGTH(input) - cursor(s) < n →
        #|  !(walk(n, limit, window, input, s) == Exhausted)
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([@logic.thm("walk"), arith_q(q("∀ x : Num, !(x < 0)"))]),
      gen,
      @tactics.disch_tac,
      command_cases(),
      @tactics.first_x_assum(@tactics.match_mp_tac),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([progress]))),
      @logic.split_conjs(),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "walk_never_exhausted",
    q(
      (
        #|∀ limit : Option[Num], ∀ window : Num, ∀ input : List[Word[8]], ∀ s : ZState,
        #|  !(walk(1 + (8 * LENGTH(input) - cursor(s)), limit, window, input, s) == Exhausted)
      ),
    ),
    seq([
      gen,
      @tactics.match_mp_tac(@logic.thm("walk_enough_fuel")),
      @int.arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "seed_walk_output_length",
    q(
      (
        #|∀ n : Num, ∀ seed : List[Word[8]], ∀ limit : Option[Num], ∀ window : Num,
        #|∀ input : List[Word[8]], ∀ s : ZState, ∀ out : List[Word[8]], ∀ k : Num,
        #|  seed_walk(n, seed, limit, window, input, s) == Ok(out, k) →
        #|  produced(s) <= LENGTH(out)
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([@logic.thm("seed_walk")] + result_rules()),
      gen,
      command_cases(step="seed_step"),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([progress]))),
      @logic.split_conjs(),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              @logic.subst_vars(),
              rw([
                @lists.thm("LENGTH_REVERSE"),
                @equal.gsym(@logic.thm("produced")),
              ]),
              arw([]),
            ]),
          ),
          seq([
            @tactics.first_x_assum(ih => {
              @tactics.first_assum(h => @tactics.mp_tac(@drule.match_mp(ih)(h)))
            }),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma_q(
    "walk_output_length",
    q(
      (
        #|∀ n : Num, ∀ limit : Option[Num], ∀ window : Num, ∀ input : List[Word[8]],
        #|∀ s : ZState, ∀ out : List[Word[8]], ∀ k : Num,
        #|  walk(n, limit, window, input, s) == Ok(out, k) →
        #|  produced(s) <= LENGTH(out)
      ),
    ),
    seq([
      gen,
      mp_at(thm("seed_walk_output_length"), [q("n"), q("(NIL : List[Word[8]])")]),
      rw([thm("seed_walk_empty")]),
      @tactics.disch_then(t => @tactics.match_accept_tac(t)),
    ]),
  )
}

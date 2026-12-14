// CompCert v3.18, common/Separation.v. Copyright INRIA.
// See separation.mbt for the license.

///|
// alloc_parallel_rule returns an injection equal to the old one
// everywhere except at the new block. Its sole new mapping therefore
// satisfies inject_separated, even for a nonzero displacement.
fn prove_separation_alloc_global() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let separated = @tactics.prove(tm((
    $|∀ j : \{injection_type}, ∀ j' : \{injection_type}, ∀ m : Mem, ∀ n : Mem,
    #|∀ fresh : Positive, ∀ target : Positive, ∀ d : Int,
    #|!mem_valid_block(m, fresh) → !mem_valid_block(n, target) →
    #|j'(fresh) == SOME((target, d)) → (∀ b : Positive, !(b == fresh) → j'(b) == j(b)) →
    #|  inject_separated(j, j', m, n)
  )), seq([
    gens, sep_parallel_hyps(4, h => seq([
      rw([thm("inject_separated")]), gens, @tactics.disch_tac,
      @tactics.thenl(@class.asm_cases_tac(tm("(b1 : Positive) == fresh")), @list.List([
        seq([
          asm_rw([h[2], @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]),
          meson([h[0], h[1]]),
        ]),
        meson([h[3], @ind_types.distinctness("option")]),
      ])),
    ])),
  ]))
  let statement = (
    #|∀ ge : Genv[F, V], ∀ m1 : Mem, ∀ sz1 : Int, ∀ m1' : Mem, ∀ b1 : Positive,
    #|∀ m2 : Mem, ∀ sz2 : Int, ∀ m2' : Mem, ∀ b2 : Positive,
    $|∀ p : Massert, ∀ j : \{injection_type}, ∀ lo : Int, ∀ hi : Int, ∀ delta : Int,
    #|m_pred(sepconj(minjection(j, m1), sepconj(globalenv_inject(ge, j), p)), m2) →
    #|mem_alloc(m1, int_of_num(0), sz1) == (m1', b1) →
    #|mem_alloc(m2, int_of_num(0), sz2) == (m2', b2) →
    #|divides(int_of_num(8), delta) → lo == delta → hi == delta + max(int_of_num(0), sz1) →
    $|int_of_num(0) <= sz2 && sz2 <= \{ptr_max} → int_of_num(0) <= delta → hi <= sz2 →
    $|(∃ j' : \{injection_type},
    #|  m_pred(sepconj(sep_range(b2, int_of_num(0), lo), sepconj(sep_range(b2, hi, sz2),
    #|    sepconj(minjection(j', m1'), sepconj(globalenv_inject(ge, j'), p)))), m2') &&
    #|  inject_incr(j, j') && j'(b1) == SOME((b2, delta)))
  )
  let parallel = thm("alloc_parallel_rule")
  let _ = lemma("alloc_parallel_rule_2", statement, seq([
    gens, sep_parallel_hyps(9, facts => {
      let unpack = @simp.once_rewrite_rule(ths([thm("sepconj_pred")]))
      let frame = @bool.conjunct1(@bool.conjunct2(unpack(facts[0])))
      let fresh = @drule.match_mp(thm("mem_fresh_block_alloc"))
      let extension = inj_match(separated, [fresh(facts[1]), fresh(facts[2])])
      let unchanged = @drule.match_mp(thm("mem_alloc_unchanged_on"))(facts[2])
      @tactics.choose_then(h => {
        let post = @bool.conjuncts_rule(h).to_array()
        let sep = inj_match(extension, [post[2], post[3]])
        let updated = inj_match(thm("globalenv_inject_incr"), [post[1], sep, frame])
        let global = @bool.conjunct1(unpack(updated))
        let fp = @kernel.mk_comb(tm("m_footprint"), @kernel.rand(@kernel.rator(@kernel.concl(global))))
        let kept = inj_match(thm("m_invar"), [global, @bool.spec(fp, unchanged)])
        // The global assertion has an empty footprint. Inserting the
        // updated assertion leaves all three disjointness checks intact.
        seq([
          @tactics.exists_tac(@kernel.rand(@kernel.concl(post[1]))),
          rw([post[1], post[2]]), @tactics.mp_tac(post[0]),
          rw([thm("sepconj_pred"), thm("disjoint_footprint"), thm("sepconj_footprint"),
            thm("globalenv_inject_footprint"), kept]),
          @tactics.disch_then(h => {
            let clauses = @bool.conjuncts_rule(h)
            seq([@tactics.repeat_tac(@tactics.conj_tac), @tactics.first(clauses.map(@tactics.accept_tac))])
          }),
        ])
      })(inj_match(parallel, facts))
    }),
  ]))
}

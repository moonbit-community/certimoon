// CompCert v3.18, common/Separation.v, freeing in parallel.
// Copyright INRIA. See separation.mbt for the license.

///|
/// The two frame ranges and the injected source jointly cover the whole
/// target interval, including when the source interval is empty.
fn prove_sep_parallel_free() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let image = lemma("minjection_footprint_intro", (
    $|∀ j : \{injection_type}, ∀ m : Mem, ∀ b : Positive, ∀ b' : Positive, ∀ delta : Int,
    #|∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission, j(b) == SOME((b', delta)) →
    #|mem_perm(m, b, x, k, p) → m_footprint(minjection(j, m), b', x + delta)
  ), seq([
    rw([thm("minjection_footprint")]),
    @tactics.match_accept_tac(@simp.rewrite_rule(ths([thm("minjection_image")]))(thm("minjection_image_intro"))),
  ]))
  let split = int_arith_rule((
    #|∀ lo : Int, ∀ hi : Int, ∀ delta : Int, ∀ sz1 : Int, ∀ sz2 : Int,
    #|lo == delta → hi == delta + max(int_of_num(0), sz1) →
    #|(∀ i : Int, int_of_num(0) <= i && i < sz2 →
    #|  (int_of_num(0) <= i && i < lo) || (hi <= i && i < sz2) ||
    #|  (int_of_num(0) <= i - delta && i - delta < sz1))
  ))
  let covered = tm((
    #|∀ i : Int, int_of_num(0) <= i && i < (sz2 : Int) →
    #|mem_perm((m2 : Mem), (b2 : Positive), i, Cur, Freeable) && !m_footprint((p : Massert), b2, i) &&
    $|(m_footprint(minjection((j : \{injection_type}), (m1 : Mem)), b2, i) →
    #|  int_of_num(0) <= i - (delta : Int) && i - delta < (sz1 : Int))
  ))
  let target = tm("mem_range_perm((m2 : Mem), (b2 : Positive), int_of_num(0), (sz2 : Int), Cur, Freeable)")
  let apart = thm("disjoint_footprint")
  let _ = lemma("free_parallel_rule", (
    $|∀ j : \{injection_type}, ∀ m1 : Mem, ∀ b1 : Positive, ∀ sz1 : Int, ∀ m1' : Mem,
    #|∀ m2 : Mem, ∀ b2 : Positive, ∀ sz2 : Int, ∀ lo : Int, ∀ hi : Int, ∀ delta : Int, ∀ p : Massert,
    #|m_pred(sepconj(sep_range(b2, int_of_num(0), lo), sepconj(sep_range(b2, hi, sz2),
    #|  sepconj(minjection(j, m1), p))), m2) →
    #|mem_free(m1, b1, int_of_num(0), sz1) == SOME(m1') → j(b1) == SOME((b2, delta)) →
    #|lo == delta → hi == delta + max(int_of_num(0), sz1) →
    #|(∃ m2' : Mem, mem_free(m2, b2, int_of_num(0), sz2) == SOME(m2') &&
    #|  m_pred(sepconj(minjection(j, m1'), p), m2'))
  ), seq([
    gens, rw([thm("sepconj_pred"), thm("minjection_pred")]), sep_parallel_hyps(5, h => {
      let f = @bool.conjuncts_rule(h[0]).to_array()
      let source = mp("mem_free_range_perm", h[1])
      let prev = mp("mem_perm_free_3", h[1])
      let before = @simp.rewrite_rule(ths([apart]))(f[4])
      let cases = inj_match(split, [h[3], h[4]])
      let cancel = int_arith_rule("∀ x : Int, ∀ d : Int, x - d + d == x")
      fn outside(n : Int, edge : @kernel.Thm) -> @tactics.Tactic raise {
        let grant = @bool.conjuncts_rule(@simp.rewrite_rule(ths([thm("sep_range_pred")]))(f[n])).to_array()[2]
        let disj = @simp.rewrite_rule(ths([thm("sepconj_footprint"), thm("sep_range_footprint")]))(
          @bool.spec(tm("(b2 : Positive)"), @simp.rewrite_rule(ths([apart]))(f[6 - n])))
        meson([edge, grant, disj])
      }
      let classify = seq([
        @tactics.gen_tac, @tactics.disch_then(inside => @tactics.disj_cases_then2(
          a => outside(0, a),
          @tactics.disj_cases_then2(b => outside(1, b), mid => {
            let perm = @drule.match_mp(@simp.rewrite_rule(ths([thm("mem_range_perm")]))(source))(mid)
            let lifted = @simp.rewrite_rule(ths([cancel]))(inj_match(thm("mem_perm_inject"), [h[2], f[2], perm]))
            let hit = @simp.rewrite_rule(ths([cancel]))(inj_match(image, [h[2], perm]))
            meson([lifted, hit, mid, before])
          }),
        )(@drule.match_mp(cases)(inside))),
      ])
      let disjoint = inj_match(thm("mem_inj_disjoint_range"), [mp("mem_mi_no_overlap", f[2]), h[2], source])
      let left = inj_match(thm("mem_free_left_inject"), [f[2], h[1]])
      fn after(coverage : @kernel.Thm, range : @kernel.Thm) -> @tactics.Tactic raise {
        let m = tm("(m2' : Mem)")
        @tactics.x_choose_then(m)(step => {
          let right = inj_match(thm("mem_free_right_inject"), [left, step])
          let preserve = seq([
            @tactics.match_mp_tac(right), gens, sep_parallel_hyps(3, facts => {
              let previous = @drule.match_mp(prev)(facts[1])
              let hit = inj_match(image, [facts[0], previous])
              let cls = @bool.conjuncts_rule(@drule.match_mp(coverage)(facts[2])).to_array()
              let middle = @bool.mp(cls[2], hit)
              @tactics.thenl(@class.asm_cases_tac(tm("(src : Positive) == b1")), @list.List([
                seq([
                  have("(shift : Int) == delta", seq([@tactics.mp_tac(facts[0]),
                    asm_rw([h[2], @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]), meson([])])),
                  @tactics.mp_tac(facts[1]), @tactics.mp_tac(middle),
                  asm_rw([mp("mem_free_perm", h[1]), int_arith_rule("∀ x : Int, ∀ d : Int, x + d - d == x")]),
                  meson([]),
                ]),
                @tactics.first_assum(diff => seq([
                  @tactics.mp_tac(inj_match(disjoint, [diff, facts[0], previous])),
                  @tactics.mp_tac(middle), int_arith(),
                ])),
              ]))
            }),
          ])
          let keep = seq([
            @tactics.match_mp_tac(mp("m_invar", f[3])),
            @tactics.match_mp_tac(mp("mem_free_unchanged_on", step)), meson([coverage]),
          ])
          let fp = [apart, thm("minjection_footprint")]
          seq([
            @tactics.exists_tac(m), rw([step]),
            @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
              preserve, keep, seq([rw(fp), meson([@simp.rewrite_rule(ths(fp))(f[4]), prev])]),
            ])),
          ])
        })(mp("mem_range_perm_free", range))
      }
      seq([
        @tactics.subgoal_then(covered, all => seq([
          @tactics.subgoal_then(target, range => after(all, range)), rw([thm("mem_range_perm")]), meson([all]),
        ])),
        classify,
      ])
    }),
  ]))
}

///|
fn prove_separation_parallel() -> Unit raise {
  prove_sep_parallel_access()
  prove_sep_parallel_alloc()
  prove_sep_parallel_free()
}

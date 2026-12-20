// CompCert v3.18, common/Separation.v, allocating in parallel.
// Copyright INRIA. See separation.mbt for the license.

///|
fn sep_parallel_apply(
  rule : @kernel.Thm, steps : Array[@tactics.Tactic], finish : @tactics.ThmTactic,
) -> @tactics.Tactic raise {
  fn prove(i : Int, th : @kernel.Thm) -> @tactics.Tactic raise {
    if i == steps.length() {
      finish(th)
    } else {
      let premise = @kernel.rand(@kernel.rator(@kernel.concl(th)))
      seq([
        @tactics.subgoal_then(premise, h => prove(i + 1, @bool.mp(th, h))),
        steps[i],
      ])
    }
  }
  prove(0, rule)
}

///|
fn prove_sep_parallel_alloc() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let grant = lemma("minjection_alloc_grant", (
    #|∀ m : Mem, ∀ sz : Int, ∀ n : Mem, ∀ b : Positive,
    #|mem_alloc(m, int_of_num(0), sz) == (n, b) →
    #|  (∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission,
    #|    int_of_num(0) <= x && x < sz → mem_perm(n, b, x, k, p))
  ), seq([
    gens, @tactics.disch_then(h => meson([mp("mem_perm_alloc_2", h), thm("mem_perm_implies"),
      @bool.conjuncts_rule(thm("perm_order_rules")).to_array()[1]])),
  ]))
  let image = lemma("minjection_alloc_image", (
    $|∀ j : \{injection_type}, ∀ j' : \{injection_type},
    #|∀ m1 : Mem, ∀ sz1 : Int, ∀ m1' : Mem, ∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int,
    #|mem_alloc(m1, int_of_num(0), sz1) == (m1', b1) →
    #|j'(b1) == SOME((b2, delta)) → (∀ b : Positive, !(b == b1) → j'(b) == j(b)) →
    #|(∀ b : Positive, ∀ ofs : Int, m_footprint(minjection(j', m1'), b, ofs) →
    #|  b == b2 && delta <= ofs && ofs < delta + sz1 || m_footprint(minjection(j, m1), b, ofs))
  ), seq([
    gens, rw([thm("minjection_footprint")]), sep_parallel_hyps(3, h => seq([
      gens, @tactics.disch_then(hit => sep_parallel_choose(2, hit, data => {
        let (map, perm) = @bool.conj_pair(data)
        let src = @kernel.rand(@equal.lhs(@kernel.concl(map)))
        @tactics.thenl(@class.asm_cases_tac(@basics.mk_eq(src, tm("(b1 : Positive)"))), @list.List([
          seq([
            @tactics.disj1_tac, @tactics.mp_tac(perm), @tactics.mp_tac(map),
            asm_rw([h[1], @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]),
            @tactics.strip_tac, subst_vars(), rw([]),
            @tactics.disch_then(x => seq([@tactics.mp_tac(@drule.match_mp(mp("mem_perm_alloc_3", h[0]))(x)), int_arith()])),
          ]),
          seq([@tactics.disj2_tac, meson([mp("mem_perm_alloc_4", h[0]), h[2], map, perm])]),
        ]))
      })),
    ])),
  ]))
  let _ = lemma("alloc_parallel_rule", (
    #|∀ m1 : Mem, ∀ sz1 : Int, ∀ m1' : Mem, ∀ b1 : Positive,
    #|∀ m2 : Mem, ∀ sz2 : Int, ∀ m2' : Mem, ∀ b2 : Positive,
    $|∀ p : Massert, ∀ j : \{injection_type}, ∀ lo : Int, ∀ hi : Int, ∀ delta : Int,
    #|m_pred(sepconj(minjection(j, m1), p), m2) →
    #|mem_alloc(m1, int_of_num(0), sz1) == (m1', b1) →
    #|mem_alloc(m2, int_of_num(0), sz2) == (m2', b2) →
    #|divides(int_of_num(8), delta) → lo == delta → hi == delta + max(int_of_num(0), sz1) →
    $|int_of_num(0) <= sz2 && sz2 <= \{ptr_max} → int_of_num(0) <= delta → hi <= sz2 →
    $|(∃ j' : \{injection_type},
    #|  m_pred(sepconj(sep_range(b2, int_of_num(0), lo), sepconj(sep_range(b2, hi, sz2),
    #|    sepconj(minjection(j', m1'), p))), m2') &&
    #|  inject_incr(j, j') && j'(b1) == SOME((b2, delta)) &&
    #|  (∀ b : Positive, !(b == b1) → j'(b) == j(b)))
  ), seq([
    gens, rw([thm("sepconj_pred"), thm("minjection_pred")]), sep_parallel_hyps(9, h => {
      let old = @bool.conjuncts_rule(h[0]).to_array()
      let right = inj_match(thm("mem_alloc_right_inject"), [old[0], h[2]])
      let moved = inj_match(thm("mem_alloc_left_mapped_inject"), [right, h[1], mp("mem_valid_new_block", h[2])])
      let req = @bool.spec(tm("(delta : Int)"), moved)
      let fresh = mp("mem_fresh_block_alloc", h[2])
      let mapped = mp("mem_mi_mappedblocks", old[0])
      let grants = @drule.match_mp(grant)(h[2])
      let bounds = seq([@tactics.mp_tac(h[8]), @tactics.mp_tac(h[7]), @tactics.mp_tac(h[6]),
        @tactics.mp_tac(h[5]), @tactics.mp_tac(h[4]), asm_int_arith()])
      let fresh_j = tm("(j' : \{injection_type})")
      sep_parallel_apply(req, [
        bounds,
        int_arith(),
        seq([gens, @tactics.disch_then(x => seq([
          @tactics.mp_tac(@drule.match_mp(mp("mem_perm_alloc_3", h[2]))(x)), bounds,
        ]))]),
        seq([gens, @tactics.disch_tac, @tactics.match_mp_tac(grants), bounds]),
        seq([rw([thm("mem_inj_offset_aligned")]), meson([h[3], thm("min_safe_alignment_8"),
          @int.integer_rule(tm("∀ a : Int, ∀ b : Int, ∀ c : Int, divides(a, b) && divides(b, c) → divides(a, c)"))])]),
        meson([fresh, mapped]),
      ], @tactics.x_choose_then(fresh_j)(res => {
        let facts = @bool.conjuncts_rule(res).to_array()
        let contain = inj_match(image, [h[1], facts[2], facts[3]])
        let keep = @drule.match_mp(thm("m_invar"))(old[1])
        let pred = @drule.match_mp(keep)(@bool.spec(tm("m_footprint((p : Massert))"), mp("mem_alloc_unchanged_on", h[2])))
        let apart = thm("disjoint_footprint")
        let old_sep = @simp.rewrite_rule(ths([apart]))(old[2])
        let valid_p = mp("m_valid", old[1])
        let valid_j = @drule.match_mp(@simp.rewrite_rule(ths([thm("minjection_pred")]))(
          @bool.spec(tm("minjection((j : \{injection_type}), (m1 : Mem))"), thm("m_valid"))))(old[0])
        let range = seq([
          rw([thm("sep_range_pred")]), @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(@list.List([bounds, seq([gens, @tactics.disch_tac, @tactics.match_mp_tac(grants), bounds])])),
        ])
        let untouched = seq([
          rw([apart, thm("sepconj_footprint"), thm("sep_range_footprint")]), gens,
          @tactics.strip_tac, subst_vars(), @tactics.strip_tac,
          @tactics.first(@list.List([
            @tactics.first_assum(h => @tactics.disj_cases_then2(
              @tactics.strip_assume_tac, x => @tactics.assume_tac(x),
            )(@drule.match_mp(contain)(h))),
            @tactics.all_tac,
          ])),
          @tactics.first(@list.List([bounds, meson([valid_j, valid_p, fresh])])),
        ])
        seq([
          @tactics.exists_tac(fresh_j), rw([facts[0], facts[1], facts[2], facts[3], pred]),
          @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
            range, range, seq([rw([apart]), meson([contain, old_sep, valid_p, fresh])]), untouched, untouched,
          ])),
        ])
      }))
    }),
  ]))
}

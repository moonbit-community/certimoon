// CompCert's common/Memory.v (v3.18), allocation under generic
// injections, lines 2596–2679.
// mem_alloc_range_size bounds a nonempty permitted interval in a fresh
// block. mem_alloc_left_inj shares the old-block argument between the
// mapped and unmapped cases. The proofs for free and drop_perm are in
// memory_inj_free_drop.mbt.

///|
fn define_memory_inj_alloc() -> Unit raise {
  let _ = def(
    "mem_inj_offset_aligned",
    "∀ delta : Int, ∀ size : Int, mem_inj_offset_aligned(delta, size) == divides(min_safe_alignment(size), delta)",
  )
}

///|
fn inj_fields(perm : @tactics.Tactic, align : @tactics.Tactic, contents : @tactics.Tactic) -> @tactics.Tactic raise {
  seq([
    rw([thm("mem_mem_inj")]),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      perm, @tactics.thenl(@tactics.conj_tac, @list.List([align, contents])),
    ])),
  ])
}

///|
fn prove_memory_inj_alloc() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let alloc = "mem_alloc(m1, lo, hi) == (m1', fresh)"
  let env = inj_env + "∀ lo : Int, ∀ hi : Int, ∀ m1' : Mem, ∀ fresh : Positive, "
  let _ = lemma(
    "mem_alloc_right_inj",
    inj_env + "∀ lo : Int, ∀ hi : Int, ∀ fresh : Positive, ∀ m2' : Mem, mem_mem_inj(f, m1, m2) → mem_alloc(m2, lo, hi) == (m2', fresh) → mem_mem_inj(f, m1, m2')",
    seq([
      gens, @tactics.disch_then(inj => @tactics.disch_then(allocation => inj_fields(
        meson([mp("mem_perm_alloc_1", allocation), mp("mem_mi_perm", inj)]),
        @tactics.accept_tac(mp("mem_mi_align", inj)),
        seq([
          gens, @tactics.disch_then(mapped => @tactics.disch_then(readable => {
            let valid = mp("mem_perm_valid_block", inj_match(thm("mem_mi_perm"), [inj, mapped, readable]))
            let old = inj_match(thm("mem_valid_not_valid_diff"), [valid, mp("mem_fresh_block_alloc", allocation)])
            return seq([
              @tactics.mp_tac(inj_match(thm("mem_mi_memval"), [inj, mapped, readable])),
              @tactics.assume_tac(old), asm_simp([mp("mem_alloc_contents", allocation), @lib.thm("pmap_gso")]),
            ])
          })),
        ]),
      ))),
    ]),
  )
  let range = thm("mem_range_perm")
  let size = lemma(
    "mem_alloc_range_size",
    "∀ m : Mem, ∀ lo : Int, ∀ hi : Int, ∀ m' : Mem, ∀ fresh : Positive, mem_alloc(m, lo, hi) == (m', fresh) → (∀ x : Int, ∀ sz : Int, ∀ k : Perm_kind, ∀ p : Permission, sz > int_of_num(0) → mem_range_perm(m', fresh, x, x + sz, k, p) → sz <= hi - lo)",
    seq([
      gens, @tactics.disch_then(allocation => seq([
        gens, rw([range]), @tactics.disch_tac, @tactics.disch_then(permissions => {
          let in_block = mp("mem_perm_alloc_3", allocation)
          let endpoints = int_arith_rule("∀ x : Int, ∀ sz : Int, sz > int_of_num(0) → (x <= x && x < x + sz) && (x <= x + sz - int_of_num(1) && x + sz - int_of_num(1) < x + sz)")
          return @tactics.first_assum(h => {
            let inside = @drule.match_mp(@bool.ispecl(@list.List([tm("(x : Int)"), tm("(sz : Int)")]), endpoints))(h)
            let first = @drule.match_mp(in_block)(@bool.mp(@bool.ispec(tm("(x : Int)"), permissions), @bool.conjunct1(inside)))
            let last = @drule.match_mp(in_block)(@bool.mp(@bool.ispec(tm("(x : Int) + sz - int_of_num(1)"), permissions), @bool.conjunct2(inside)))
            seq([@tactics.mp_tac(first), @tactics.mp_tac(last), int_arith()])
          })
        }),
      ])),
    ]),
  )
  let grant = "(∀ dst : Positive, ∀ shift : Int, f(fresh) == SOME((dst, shift)) → mem_inj_offset_aligned(shift, hi - lo) && (∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission, lo <= x && x < hi → mem_perm(m2, dst, x + shift, k, p)))"
  let left = lemma(
    "mem_alloc_left_inj",
    env + "mem_mem_inj(f, m1, m2) → \{alloc} → \{grant} → mem_mem_inj(f, m1', m2)",
    seq([
      gens, @tactics.disch_then(inj => @tactics.disch_then(allocation => @tactics.disch_then(granted => {
        let old_perm = mp("mem_perm_alloc_4", allocation)
        let is_fresh = @class.asm_cases_tac(tm("(b1 : Positive) == fresh"))
        return inj_fields(
          seq([gens, @tactics.thenl(is_fresh, @list.List([
            seq([asm_rw([]), meson([granted, mp("mem_perm_alloc_3", allocation)])]),
            meson([mp("mem_mi_perm", inj), old_perm]),
          ]))]),
          seq([gens, @tactics.thenl(is_fresh, @list.List([
            seq([
              asm_rw([]), @tactics.disch_then(mapped => seq([
                @tactics.assume_tac(@simp.rewrite_rule(ths([thm("mem_inj_offset_aligned")]))(@bool.conjunct1(@drule.match_mp(granted)(mapped)))),
                meson([
                  @drule.match_mp(size)(allocation), thm("min_safe_alignment_mono"),
                  @int.integer_rule(tm("∀ a : Int, ∀ b : Int, ∀ c : Int, divides(a, b) && divides(b, c) → divides(a, c)")),
                ]),
              ])),
            ]),
            seq([rw([range]), meson([@simp.rewrite_rule(ths([range]))(mp("mem_mi_align", inj)), old_perm])]),
          ]))]),
          seq([gens, is_fresh, asm_simp([mp("mem_alloc_contents", allocation), @lib.thm("pmap_gss"), @lib.thm("pmap_gso"), @lib.thm("zmap_gi"), thm("memval_inject_undef_l")]),
            meson([mp("mem_mi_memval", inj), old_perm])]),
        )
      }))),
    ]),
  )
  let _ = lemma(
    "mem_alloc_left_unmapped_inj",
    env + "mem_mem_inj(f, m1, m2) → \{alloc} → f(fresh) == NONE → mem_mem_inj(f, m1', m2)",
    seq([gens, @tactics.disch_then(inj => @tactics.disch_then(allocation => seq([
      @tactics.disch_tac, @tactics.match_mp_tac(inj_match(left, [inj, allocation])), asm_rw([@ind_types.distinctness("option")]),
    ])))]),
  )
  let _ = lemma(
    "mem_alloc_left_mapped_inj",
    env + "∀ b2 : Positive, ∀ delta : Int, mem_mem_inj(f, m1, m2) → \{alloc} → mem_valid_block(m2, b2) → mem_inj_offset_aligned(delta, hi - lo) → (∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, lo <= ofs && ofs < hi → mem_perm(m2, b2, ofs + delta, k, p)) → f(fresh) == SOME((b2, delta)) → mem_mem_inj(f, m1', m2)",
    seq([gens, @tactics.disch_then(inj => @tactics.disch_then(allocation => seq([
      @tactics.repeat_tac(@tactics.disch_tac), @tactics.match_mp_tac(inj_match(left, [inj, allocation])),
      asm_rw([@ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]), strip(), subst_vars(), asm_rw([]), meson([]),
    ])))]),
  )
}

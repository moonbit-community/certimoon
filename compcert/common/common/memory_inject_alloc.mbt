// CompCert's common/Memory.v (v3.18), memory injections and allocation.
// mem_add_inj names Coq's local injection that maps the new source block
// and agrees with the previous injection on all other blocks.

///|
fn define_memory_inject_alloc() -> Unit raise {
  let _ = def(
    "mem_add_inj",
    "∀ f : \{injection_type}, ∀ fresh : Positive, ∀ target : Positive, ∀ d : Int, ∀ b : Positive, mem_add_inj(f, fresh, target, d, b) == (if b == fresh { SOME((target, d)) } else { f(b) })",
  )
}

///|
fn prove_memory_inject_alloc() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let alloc_args = "∀ lo : Int, ∀ hi : Int, ∀ n : Mem, ∀ fresh : Positive, "
  let before = "mem_inject(f, m1, m2) → "
  let after = "mem_alloc(m1, lo, hi) == (n, fresh) → "
  let _ = lemma(
    "mem_alloc_right_inject",
    inj_env + alloc_args + before + "mem_alloc(m2, lo, hi) == (n, fresh) → mem_inject(f, m1, n)",
    seq([gens, @tactics.disch_then(old => @tactics.disch_then(alloc => {
      let mapped = mp("mem_mi_mappedblocks", old)
      let fresh = mp("mem_fresh_block_alloc", alloc)
      prove_inject_fields([
        @tactics.accept_tac(inj_match(thm("mem_alloc_right_inj"), [mp("mem_mi_inj", old), alloc])),
        @tactics.accept_tac(mp("mem_mi_freeblocks", old)),
        meson([mapped, mp("mem_valid_block_alloc", alloc)]),
        @tactics.accept_tac(mp("mem_mi_no_overlap", old)),
        @tactics.accept_tac(mp("mem_mi_representable", old)),
        meson([mp("mem_mi_perm_inv", old), mp("mem_perm_alloc_4", alloc), mapped, fresh, thm("mem_valid_not_valid_diff")]),
        @tactics.accept_tac(mp("mem_mi_metadata", old)),
      ])
    }))]),
  )
  let unchanged = "(∀ b : Positive, !(b == fresh) → f'(b) == f(b))"
  let _ = lemma(
    "mem_alloc_left_unmapped_inject",
    inj_env + alloc_args + before + after + "(∃ f' : \{injection_type}, mem_inject(f', n, m2) && inject_incr(f, f') && f'(fresh) == NONE && \{unchanged})",
    seq([gens, @tactics.disch_then(old => @tactics.disch_then(alloc => {
      let none = @drule.match_mp(mp("mem_mi_freeblocks", old))(mp("mem_fresh_block_alloc", alloc))
      let inherited = @tactics.prove(tm("mem_alloc(m1, lo, hi) == (n, fresh) → (f : \{injection_type})(fresh) == NONE → (∀ b : Positive, ∀ b' : Positive, ∀ d : Int, ∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission, f(b) == SOME((b', d)) → mem_perm(n, b, x, k, p) → mem_perm(m1, b, x, k, p))"),
        @tactics.disch_then(a => @tactics.disch_then(no_image =>
          seq([gens, @tactics.disch_tac, have("!((b : Positive) == fresh)", meson([no_image, @ind_types.distinctness("option")])),
            meson([mp("mem_perm_alloc_4", a)])]))))
      let old_byte = @bool.mp(@bool.mp(inherited, alloc), none)
      let nop = thm("mem_meminj_no_overlap")
      seq([
        @tactics.exists_tac(tm("(f : \{injection_type})")), rw([none, thm("inject_incr_refl")]),
        prove_inject_fields([
          @tactics.accept_tac(inj_match(thm("mem_alloc_left_unmapped_inj"), [mp("mem_mi_inj", old), alloc, none])),
          meson([mp("mem_mi_freeblocks", old), mp("mem_valid_block_alloc", alloc)]),
          @tactics.accept_tac(mp("mem_mi_mappedblocks", old)),
          seq([rw([nop]), meson([@simp.rewrite_rule(ths([nop]))(mp("mem_mi_no_overlap", old)), old_byte])]),
          meson([mp("mem_mi_representable", old), old_byte]),
          meson([mp("mem_mi_perm_inv", old), old_byte, mp("mem_perm_alloc_1", alloc)]),
          meson([mp("mem_mi_metadata", old), old_byte]),
        ]),
      ])
    }))]),
  )
  let add = thm("mem_add_inj")
  let fa = "mem_add_inj(f, fresh, target, d)"
  let fb = "∀ f : \{injection_type}, ∀ fresh : Positive, ∀ target : Positive, ∀ d : Int, "
  let distinct = @ind_types.distinctness("option")
  let incr = lemma(
    "mem_add_inj_incr",
    fb + "f(fresh) == NONE → inject_incr(f, \{fa})",
    seq([gens, @tactics.disch_tac, rw([thm("inject_incr"), add]), gens, @class.asm_cases_tac(tm("(b : Positive) == fresh")), asm_rw([distinct])]),
  )
  let noperm = @tactics.prove(
    tm("∀ m : Mem, ∀ b : Positive, !mem_valid_block(m, b) → (∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission, !mem_perm(m, b, x, k, p))"),
    meson([thm("mem_perm_valid_block")]),
  )
  let _ = lemma(
    "mem_add_inj_old_memory",
    inj_env + "∀ fresh : Positive, ∀ target : Positive, ∀ d : Int, mem_mem_inj(f, m1, m2) → !mem_valid_block(m1, fresh) → f(fresh) == NONE → mem_mem_inj(\{fa}, m1, m2)",
    seq([gens, @tactics.disch_then(old => @tactics.disch_then(invalid => @tactics.disch_then(none => {
      let none_at = @drule.match_mp(noperm)(invalid)
      let rel = @bool.ispecl(@list.List([tm("(f : \{injection_type})"), tm("(fresh : Positive)"), tm("(target : Positive)"), tm("(d : Int)")]), incr)
      let incr = @bool.mp(rel, none)
      let split = @class.asm_cases_tac(tm("(b1 : Positive) == fresh"))
      inj_fields(
        seq([gens, split, asm_rw([add, none_at]), meson([mp("mem_mi_perm", old)])]),
        seq([gens, @tactics.thenl(split, @list.List([
          seq([asm_rw([thm("mem_range_perm"), none_at]), meson([int_arith_rule("∀ x : Int, ∀ sz : Int, sz > int_of_num(0) → x <= x && x < x + sz")])]),
          seq([asm_rw([add]), meson([mp("mem_mi_align", old)])]),
        ]))]),
        seq([gens, split, asm_rw([add, none_at]), meson([mp("mem_mi_memval", old), incr, thm("memval_inject_incr")])]),
      )
    })))]),
  )
  prove_mapped_allocations()
}

///|
fn prove_mapped_allocations() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let add = thm("mem_add_inj")
  let nop = thm("mem_meminj_no_overlap")
  let fa = "mem_add_inj(f, fresh, target, d)"
  let blocks = "∀ lo : Int, ∀ hi : Int, ∀ n : Mem, ∀ fresh : Positive, ∀ target : Positive, ∀ d : Int, "
  let args = inj_env + blocks
  let allocation = "mem_alloc(m1, lo, hi) == (n, fresh)"
  let grant = "(∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission, lo <= x && x < hi → mem_perm(m2, target, x + d, k, p))"
  let sep = "(∀ b : Positive, ∀ delta : Int, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, f(b) == SOME((target, delta)) → mem_perm(m1, b, ofs, k, p) → !(lo + d <= ofs + delta && ofs + delta < hi + d))"
  let range = "(∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m2, target, x, k, p) → d == int_of_num(0) || int_of_num(0) <= x && x < \{ptr_max})"
  let option_eq = [@ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]
  let new_overlap = lemma(
    "mem_alloc_add_inj_no_overlap",
    "∀ f : \{injection_type}, ∀ m1 : Mem, " + blocks + "mem_meminj_no_overlap(f, m1) → \{allocation} → \{sep} → mem_meminj_no_overlap(\{fa}, n)",
    seq([gens, @tactics.disch_then(old => @tactics.disch_then(alloc => @tactics.disch_then(safe => {
      let within = mp("mem_perm_alloc_3", alloc)
      let outside = mp("mem_perm_alloc_4", alloc)
      let conflict = int_arith_rule("∀ x : Int, ∀ y : Int, ∀ lo : Int, ∀ hi : Int, ∀ d : Int, lo <= x && x < hi → x + d == y → lo + d <= y && y < hi + d")
      let one_fresh = seq([
        @tactics.assume_tac(within), @tactics.assume_tac(outside), @tactics.assume_tac(safe),
        asm_rw([add] + option_eq), strip(), subst_vars(), meson([conflict]),
      ])
      let right = @class.asm_cases_tac(tm("(b2 : Positive) == fresh"))
      seq([rw([nop]), gens, @tactics.thenl(@class.asm_cases_tac(tm("(b1 : Positive) == fresh")), @list.List([
        @tactics.thenl(right, @list.List([asm_rw([]), one_fresh])),
        @tactics.thenl(right, @list.List([one_fresh, seq([asm_rw([add]), meson([@simp.rewrite_rule(ths([nop]))(old), outside])])])),
      ]))])
    })))]),
  )
  let u = "integers_unsigned((ofs : Word[64]))"
  let pc = (x : String) => "mem_perm(n, fresh, \{x}, Max, Nonempty)"
  let result = "d >= int_of_num(0) && int_of_num(0) <= \{u} + d && \{u} + d <= \{ptr_max}"
  let fresh_repr = lemma(
    "mem_alloc_new_representable",
    "∀ m1 : Mem, ∀ m2 : Mem, ∀ lo : Int, ∀ hi : Int, ∀ n : Mem, ∀ fresh : Positive, ∀ target : Positive, ∀ d : Int, \{allocation} → int_of_num(0) <= d && d <= \{ptr_max} → \{range} → \{grant} → (∀ ofs : Word[64], \{pc(u)} || \{pc(u + " - int_of_num(1)")} → \{result})",
    seq([gens, @tactics.disch_then(alloc => @tactics.disch_then(bounds => @tactics.disch_then(representable => @tactics.disch_then(allow => {
      let bounds_at = @tactics.prove(tm("\{allocation} → \{range} → \{grant} → (∀ x : Int, mem_perm(n, fresh, x, Max, Nonempty) → d == int_of_num(0) || int_of_num(0) <= x + d && x + d < \{ptr_max})"),
        @tactics.disch_then(a => meson([mp("mem_perm_alloc_3", a)])))
      let byte = @bool.mp(@bool.mp(@bool.mp(bounds_at, alloc), representable), allow)
      let uint = @simp.rewrite_rule(ths([@words.thm("DIMINDEX_64")]))(@bool.ispec(tm("(ofs : Word[64])"), thm("integers_unsigned_range_2")))
      let arith = int_arith_rule("∀ x : Int, ∀ d : Int, ∀ limit : Int, int_of_num(0) <= d && d <= limit → int_of_num(0) <= x && x <= limit → (d == int_of_num(0) || int_of_num(0) <= x + d && x + d < limit) || (d == int_of_num(0) || int_of_num(0) <= (x - int_of_num(1)) + d && (x - int_of_num(1)) + d < limit) → d >= int_of_num(0) && int_of_num(0) <= x + d && x + d <= limit")
      seq([gens, @tactics.disch_tac, meson([byte, bounds, uint, arith])])
    }))))]),
  )
  let pre = "mem_inject(f, m1, m2) → \{allocation} → mem_valid_block(m2, target) → int_of_num(0) <= d && d <= \{ptr_max} → d == int_of_num(0) || int_of_num(0) <= lo → \{range} → \{grant} → mem_inj_offset_aligned(d, hi - lo) → \{sep} → "
  let image = "(∀ b : Positive, !(b == fresh) → f'(b) == f(b))"
  let mapped = lemma(
    "mem_alloc_left_mapped_inject",
    args + pre + "(∃ f' : \{injection_type}, mem_inject(f', n, m2) && inject_incr(f, f') && f'(fresh) == SOME((target, d)) && \{image})",
    seq([gens, @tactics.disch_then(old => @tactics.disch_then(alloc => @tactics.disch_then(valid =>
      @tactics.disch_then(bounds => @tactics.disch_then(nonnegative => @tactics.disch_then(representable =>
        @tactics.disch_then(grant => @tactics.disch_then(align => @tactics.disch_then(safe => {
          let fresh = mp("mem_fresh_block_alloc", alloc)
          let none = @drule.match_mp(mp("mem_mi_freeblocks", old))(fresh)
          let extra = [tm("(fresh : Positive)"), tm("(target : Positive)"), tm("(d : Int)")]
          let incr = @bool.mp(@bool.ispecl(@list.List([tm("(f : \{injection_type})")] + extra), thm("mem_add_inj_incr")), none)
          let extend_old = @bool.ispecl(@list.List([tm("(f : \{injection_type})"), tm("(m1 : Mem)"), tm("(m2 : Mem)")] + extra), thm("mem_add_inj_old_memory"))
          let updated = inj_match(extend_old, [mp("mem_mi_inj", old), fresh, none])
          let mapped = @tactics.prove(tm("\{fa}(fresh) == SOME((target, d))"), rw([add]))
          let mi = inj_match(thm("mem_alloc_left_mapped_inj"), [updated, alloc, valid, align, grant, mapped])
          let changes = @tactics.prove(tm("∀ b : Positive, !(b == fresh) → \{fa}(b) == (f : \{injection_type})(b)"), seq([strip(), asm_rw([add])]))
          let oldperm = mp("mem_perm_alloc_4", alloc)
          let case_on = (b : String) => @class.asm_cases_tac(tm("(\{b} : Positive) == fresh"))
          let cases = (b : String, when_new : @tactics.Tactic, when_old : @tactics.Tactic) => seq([gens, @tactics.thenl(case_on(b), @list.List([when_new, when_old]))])
          let new_repr = inj_match(fresh_repr, [alloc, bounds, representable, grant])
          let all = @tactics.prove(tm("\{allocation} → (∀ x : Int, ∀ k : Perm_kind, ∀ q : Permission, lo <= x && x < hi → mem_perm(n, fresh, x, k, q))"),
            @tactics.disch_then(a => meson([mp("mem_perm_alloc_2", a), thm("mem_perm_implies"), @bool.conjunct1(@bool.conjunct2(thm("perm_order_rules")))])))
          let grant_all = @bool.mp(all, alloc)
          let within = mp("mem_perm_alloc_3", alloc)
          return seq([@tactics.exists_tac(tm(fa)), rw([incr, mapped, changes]), prove_inject_fields([
            @tactics.accept_tac(mi),
            cases("b", asm_rw([mp("mem_valid_new_block", alloc)]), seq([asm_rw([add]), meson([mp("mem_mi_freeblocks", old), mp("mem_valid_block_alloc", alloc)])])),
            cases("b", seq([@tactics.assume_tac(valid), asm_rw([add] + option_eq), meson([])]), seq([asm_rw([add]), meson([mp("mem_mi_mappedblocks", old)])])),
            @tactics.accept_tac(inj_match(new_overlap, [mp("mem_mi_no_overlap", old), alloc, safe])),
            cases("b", seq([@tactics.assume_tac(new_repr), asm_rw([add] + option_eq), strip(), subst_vars(), meson([])]),
              seq([asm_rw([add]), meson([mp("mem_mi_representable", old), oldperm])])),
            cases("b1", seq([@tactics.assume_tac(grant_all), @tactics.assume_tac(within), asm_rw([add] + option_eq), strip(), subst_vars(), meson([])]),
              seq([asm_rw([add]), meson([mp("mem_mi_perm_inv", old), mp("mem_perm_alloc_1", alloc), oldperm])])),
            cases("b", seq([@tactics.assume_tac(within), @tactics.assume_tac(nonnegative), asm_rw([add] + option_eq), strip(), subst_vars(),
              meson([int_arith_rule("∀ lo : Int, ∀ x : Int, ∀ hi : Int, int_of_num(0) <= lo → lo <= x && x < hi → !(x < int_of_num(0))")])]),
              seq([asm_rw([add]), meson([mp("mem_mi_metadata", old), oldperm])])),
          ])])
        })))))))))]),
  )
  let _ = lemma(
    "mem_alloc_parallel_inject",
    inj_env + "∀ lo : Int, ∀ hi : Int, ∀ n : Mem, ∀ fresh : Positive, ∀ lo2 : Int, ∀ hi2 : Int, mem_inject(f, m1, m2) → \{allocation} → lo2 <= lo → hi <= hi2 → (∃ f' : \{injection_type}, ∃ n2 : Mem, ∃ target : Positive, mem_alloc(m2, lo2, hi2) == (n2, target) && mem_inject(f', n, n2) && inject_incr(f, f') && f'(fresh) == SOME((target, int_of_num(0))) && \{image})",
    seq([gens, @tactics.disch_then(old => @tactics.disch_then(alloc => seq([
      @tactics.disch_tac, @tactics.disch_tac,
      @tactics.strip_assume_tac(@bool.ispec(tm("mem_alloc(m2, lo2, hi2)"), @pair.thm("PAIR_SURJECTIVE"))),
      @tactics.first_assum(pair => {
        let right = inj_match(thm("mem_alloc_right_inject"), [old, pair])
        let src = inj_match(mapped, [right, alloc, mp("mem_valid_new_block", pair)])
        let src = @bool.ispec(tm("int_of_num(0)"), src)
        let aligned = @int.integer_rule(tm("∀ n : Int, divides(n, int_of_num(0))"))
        let fresh = mp("mem_fresh_block_alloc", pair)
        let no_map = mp("mem_mi_mappedblocks", old)
        let freeable = mp("mem_perm_alloc_2", pair)
        let max_nonnegative = @tactics.prove(tm("int_of_num(0) <= \{ptr_max}"),
          seq([@tactics.mp_tac(@bool.ispec(tm("64"), thm("two_power_nat_pos"))), int_arith()]))
        return seq([
          @tactics.mp_tac(@simp.rewrite_rule(ths([thm("mem_inj_offset_aligned"), aligned, @int.thm("INT_ADD_RID"),
            max_nonnegative, @int.thm("INT_LE_REFL")]))(src)),
          meson([pair, fresh, no_map, freeable, @int.thm("INT_LE_TRANS"), int_arith_rule("∀ x : Int, ∀ y : Int, ∀ z : Int, x < y && y <= z → x < z"), thm("mem_perm_implies"), thm("perm_order_rules")]),
        ])
      }),
    ])))]),
  )
}

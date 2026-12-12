// CompCert's common/Memory.v (v3.18), free_left_inject through
// drop_outside_inject. free_parallel_inject uses the one freed source
// range directly. The port's Renumber slice omits free_list.

///|
fn prove_inject_fields(fields : Array[@tactics.Tactic]) -> @tactics.Tactic raise {
  @tactics.thenl(seq([rw([thm("mem_inject")]), @tactics.repeat_tac(@tactics.conj_tac)]), @list.List(fields))
}

///|
fn prove_memory_inject_free() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let nop = thm("mem_meminj_no_overlap")
  let args = inj_env + "∀ b : Positive, ∀ lo : Int, ∀ hi : Int, "
  let before = "mem_inject(f, m1, m2) → "
  let source = "mem_free(m1, b, lo, hi) == SOME(m1')"
  let left = lemma(
    "mem_free_left_inject",
    args + "∀ m1' : Mem, " + before + "\{source} → mem_inject(f, m1', m2)",
    seq([gens, @tactics.disch_then(old => @tactics.disch_then(step => {
      let back = mp("mem_perm_free_3", step)
      prove_inject_fields([
        @tactics.accept_tac(inj_match(thm("mem_free_left_inj"), [mp("mem_mi_inj", old), step])),
        meson([mp("mem_mi_freeblocks", old), mp("mem_valid_block_free_1", step)]),
        @tactics.accept_tac(mp("mem_mi_mappedblocks", old)),
        seq([rw([nop]), meson([@simp.rewrite_rule(ths([nop]))(mp("mem_mi_no_overlap", old)), back])]),
        meson([mp("mem_mi_representable", old), back]),
        seq([rw([mp("mem_free_perm", step)]), meson([mp("mem_mi_perm_inv", old)])]),
        meson([mp("mem_mi_metadata", old), back]),
      ])
    }))]),
  )
  let excluded = "(∀ src : Positive, ∀ shift : Int, ∀ x : Int, ∀ k : Perm_kind, ∀ q : Permission, f(src) == SOME((b, shift)) → mem_perm(m1, src, x, k, q) → !(lo <= x + shift && x + shift < hi))"
  for op in ["free", "drop"] {
    let is_free = op == "free"
    let binders = if is_free { "" } else { "∀ p : Permission, " }
    let call = if is_free { "mem_free(m2, b, lo, hi)" } else { "mem_drop_perm(m2, b, lo, hi, p)" }
    let generic = if is_free { "mem_free_right_inj" } else { "mem_drop_outside_inj" }
    let valid = if is_free { "mem_valid_block_free_1" } else { "mem_drop_perm_valid_block_1" }
    let previous = if is_free { "mem_perm_free_3" } else { "mem_perm_drop_4" }
    let _ = lemma(
      generic + "ect",
      args + binders + "∀ m2' : Mem, " + before + "\{call} == SOME(m2') → \{excluded} → mem_inject(f, m1, m2')",
      seq([gens, @tactics.disch_then(old => @tactics.disch_then(step => @tactics.disch_then(safe =>
        prove_inject_fields([
          @tactics.accept_tac(inj_match(thm(generic), [mp("mem_mi_inj", old), step, safe])),
          @tactics.accept_tac(mp("mem_mi_freeblocks", old)),
          meson([mp("mem_mi_mappedblocks", old), mp(valid, step)]),
          @tactics.accept_tac(mp("mem_mi_no_overlap", old)),
          @tactics.accept_tac(mp("mem_mi_representable", old)),
          meson([mp("mem_mi_perm_inv", old), mp(previous, step)]),
          @tactics.accept_tac(mp("mem_mi_metadata", old)),
        ]),
      )))]),
    )
  }
  let _ = lemma(
    "mem_free_parallel_inject",
    args + "∀ m1' : Mem, ∀ b' : Positive, ∀ delta : Int, " + before + "\{source} → f(b) == SOME((b', delta)) → (∃ m2' : Mem, mem_free(m2, b', lo + delta, hi + delta) == SOME(m2') && mem_inject(f, m1', m2'))",
    seq([gens, @tactics.disch_then(old => @tactics.disch_then(source => @tactics.disch_then(map => {
      let range = mp("mem_free_range_perm", source)
      let target = mp("mem_range_perm_free", inj_match(thm("mem_range_perm_inj"), [mp("mem_mi_inj", old), range, map]))
      let disjoint = inj_match(thm("mem_inj_disjoint_range"), [mp("mem_mi_no_overlap", old), map, range])
      let after_source = inj_match(left, [old, source])
      let m = tm("(m2' : Mem)")
      @tactics.x_choose_then(m)(step => seq([
        @tactics.exists_tac(m), rw([step]), @tactics.match_mp_tac(inj_match(thm("mem_free_right_inject"), [after_source, step])),
        gens, @tactics.disch_then(image => @tactics.disch_then(remaining => {
          let prev = @drule.match_mp(mp("mem_perm_free_3", source))(remaining)
          @tactics.thenl(@class.asm_cases_tac(tm("(src : Positive) == b")), @list.List([
            seq([have("(shift : Int) == delta", seq([@tactics.mp_tac(image), asm_rw([map, @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]), meson([])])),
              @tactics.mp_tac(remaining), asm_rw([mp("mem_free_perm", source), int_arith_rule("∀ x : Int, ∀ y : Int, ∀ d : Int, (x + d <= y + d) == (x <= y)"), int_arith_rule("∀ x : Int, ∀ y : Int, ∀ d : Int, (x + d < y + d) == (x < y)")]), meson([])]),
            meson([disjoint, prev, image, int_arith_rule("∀ l : Int, ∀ h : Int, ∀ x : Int, x < l || x >= h → !(l <= x && x < h)")]),
          ]))
        })),
      ]))(target)
    })))]),
  )
}

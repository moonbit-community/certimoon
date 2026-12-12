// CompCert's common/Memory.v (v3.18), free_left_inj through
// drop_outside_inj, lines 2680–2824. mem_inj_update_permissions factors
// out the unchanged contents and inherited alignment fields of free and
// drop_perm. mem_drop_mapped_inj_result names Coq's record construction
// after the target drop succeeds.

///|
fn prove_memory_inj_free_drop() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let range = thm("mem_range_perm")
  let perm_args = "∀ b : Positive, ∀ x : Int, ∀ k : Perm_kind, ∀ q : Permission, "
  let source_back = (m : String) => "(\{perm_args}mem_perm(\{m}, b, x, k, q) → mem_perm(m1, b, x, k, q))"
  let forward = "(∀ src : Positive, ∀ dst : Positive, ∀ shift : Int, ∀ x : Int, ∀ k : Perm_kind, ∀ q : Permission, f(src) == SOME((dst, shift)) → mem_perm(n1, src, x, k, q) → mem_perm(n2, dst, x + shift, k, q))"
  let update = lemma(
    "mem_inj_update_permissions",
    inj_env + "∀ n1 : Mem, ∀ n2 : Mem, mem_mem_inj(f, m1, m2) → \{source_back("n1")} → mem_contents(n1) == mem_contents(m1) → mem_contents(n2) == mem_contents(m2) → \{forward} → mem_mem_inj(f, n1, n2)",
    seq([
      gens, @tactics.disch_then(inj => @tactics.disch_then(back => @tactics.disch_then(src => @tactics.disch_then(dst =>
        @tactics.disch_then(perms => inj_fields(
          @tactics.accept_tac(perms),
          seq([rw([range]), meson([@simp.rewrite_rule(ths([range]))(mp("mem_mi_align", inj)), back])]),
          seq([rw([src, dst]), meson([mp("mem_mi_memval", inj), back])]),
        )),
      )))),
    ]),
  )
  let unchanged = (m : String) => @kernel.refl(tm("mem_contents((\{m} : Mem))"))
  let identity = @tactics.prove(tm(source_back("m1")), rw([]))
  let free_fields = @drule.match_mp(thm("mem_mkmem_fields"))(@bool.spec_all(thm("mem_unchecked_free_wf")))
  let free_contents = (step : @kernel.Thm) => @simp.rewrite_rule(ths([thm("mem_unchecked_free"), free_fields]))(
    @equal.ap_term(tm("mem_contents"), mp("mem_free_result", step)),
  )
  let _ = lemma(
    "mem_free_left_inj",
    inj_env + "∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ m1' : Mem, mem_mem_inj(f, m1, m2) → mem_free(m1, b, lo, hi) == SOME(m1') → mem_mem_inj(f, m1', m2)",
    seq([gens, @tactics.disch_then(inj => @tactics.disch_then(step => {
      let back = mp("mem_perm_free_3", step)
      let perms = inj_match(update, [inj, back, free_contents(step), unchanged("m2")])
      seq([@tactics.match_mp_tac(perms), meson([mp("mem_mi_perm", inj), back])])
    }))]),
  )
  let _ = lemma(
    "mem_drop_unmapped_inj",
    inj_env + "∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ p : Permission, ∀ m1' : Mem, mem_mem_inj(f, m1, m2) → mem_drop_perm(m1, b, lo, hi, p) == SOME(m1') → f(b) == NONE → mem_mem_inj(f, m1', m2)",
    seq([gens, @tactics.disch_then(inj => @tactics.disch_then(step => {
      let back = mp("mem_perm_drop_4", step)
      let perms = inj_match(update, [inj, back, mp("mem_drop_contents", step), unchanged("m2")])
      seq([@tactics.disch_tac, @tactics.match_mp_tac(perms), meson([mp("mem_mi_perm", inj), back])])
    }))]),
  )
  let excluded = "(∀ src : Positive, ∀ shift : Int, ∀ x : Int, ∀ k : Perm_kind, ∀ q : Permission, f(src) == SOME((b, shift)) → mem_perm(m1, src, x, k, q) → !(lo <= x + shift && x + shift < hi))"
  let outside = @tactics.prove(
    tm("∀ f : \{injection_type}, ∀ m1 : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, \{excluded} → (∀ src : Positive, ∀ dst : Positive, ∀ shift : Int, ∀ x : Int, ∀ k : Perm_kind, ∀ q : Permission, f(src) == SOME((dst, shift)) → mem_perm(m1, src, x, k, q) → !(dst == b) || x + shift < lo || hi <= x + shift)"),
    seq([gens, @tactics.disch_tac, gens, @class.asm_cases_tac(tm("(dst : Positive) == b")), asm_rw([]),
      meson([int_arith_rule("∀ x : Int, ∀ l : Int, ∀ h : Int, !(l <= x && x < h) → x < l || h <= x")])]),
  )
  for entry in [
    ("mem_free_right_inj", "mem_free(m2, b, lo, hi)", "mem_perm_free_1"),
    ("mem_drop_outside_inj", "mem_drop_perm(m2, b, lo, hi, p)", "mem_perm_drop_3"),
  ] {
    let (name, operation, other) = entry
    let is_free = name == "mem_free_right_inj"
    let p = if is_free { "" } else { "∀ p : Permission, " }
    let _ = lemma(
      name,
      inj_env + "∀ b : Positive, ∀ lo : Int, ∀ hi : Int, \{p}∀ m2' : Mem, mem_mem_inj(f, m1, m2) → \{operation} == SOME(m2') → \{excluded} → mem_mem_inj(f, m1, m2')",
      seq([gens, @tactics.disch_then(inj => @tactics.disch_then(step => @tactics.disch_then(safe => {
        let contents = if is_free { free_contents(step) } else { mp("mem_drop_contents", step) }
        let perms = inj_match(update, [inj, identity, unchanged("m1"), contents])
        seq([@tactics.match_mp_tac(perms), meson([mp("mem_mi_perm", inj), mp(other, step), @drule.match_mp(outside)(safe)])])
      })))]),
    )
  }
  let args = inj_env + "∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int, ∀ lo : Int, ∀ hi : Int, ∀ p : Permission, ∀ m1' : Mem, "
  let hyps = "mem_mem_inj(f, m1, m2) → mem_drop_perm(m1, b1, lo, hi, p) == SOME(m1') → mem_meminj_no_overlap(f, m1) → f(b1) == SOME((b2, delta)) → "
  let target = "mem_drop_perm(m2, b2, lo + delta, hi + delta, p) == SOME(m2')"
  let mapped_result = lemma(
    "mem_drop_mapped_inj_result",
    args + "∀ m2' : Mem, " + hyps + "\{target} → mem_mem_inj(f, m1', m2')",
    seq([gens, @tactics.disch_then(inj => @tactics.disch_then(source => @tactics.disch_then(no_overlap =>
      @tactics.disch_then(map1 => @tactics.disch_then(dest => {
        let back = mp("mem_perm_drop_4", source)
        let disjoint = @simp.rewrite_rule(ths([@int.thm("INT_GE")]))(
          inj_match(thm("mem_inj_disjoint_range"), [no_overlap, map1, mp("mem_range_perm_drop_1", source)]),
        )
        let perms = inj_match(update, [inj, back, mp("mem_drop_contents", source), mp("mem_drop_contents", dest)])
        return seq([
          @tactics.match_mp_tac(perms), gens,
          @tactics.disch_then(mapped => @tactics.disch_then(read => {
            let old = @drule.match_mp(back)(read)
            let old_target = inj_match(thm("mem_mi_perm"), [inj, mapped, old])
            return @tactics.thenl(@class.asm_cases_tac(tm("(src : Positive) == b1")), @list.List([
              seq([
                have("(dst : Positive) == b2 && (shift : Int) == delta", seq([
                  @tactics.mp_tac(mapped), asm_rw([map1, @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]), meson([]),
                ])), @tactics.pop_assum(eq => @tactics.strip_assume_tac(eq)),
                @tactics.mp_tac(old_target), @tactics.mp_tac(read),
                asm_rw([mp("mem_drop_perm_at", source), mp("mem_drop_perm_at", dest),
                  int_arith_rule("∀ x : Int, ∀ y : Int, ∀ d : Int, (x + d <= y + d) == (x <= y)"),
                  int_arith_rule("∀ x : Int, ∀ y : Int, ∀ d : Int, (x + d < y + d) == (x < y)")]),
                @class.cond_cases_tac, rw([]), meson([]),
              ]),
              seq([
                have("!((dst : Positive) == b2) || (ofs : Int) + shift < lo + delta || hi + delta <= ofs + shift", seq([
                  @class.asm_cases_tac(tm("(dst : Positive) == b2")), asm_rw([]),
                  @tactics.mp_tac(mapped), @tactics.mp_tac(old), asm_rw([]), meson([disjoint]),
                ])),
                meson([old_target, mp("mem_perm_drop_3", dest)]),
              ]),
            ]))
          })),
        ])
      })))))]),
  )
  let _ = lemma(
    "mem_drop_mapped_inj",
    args + hyps + "(∃ m2' : Mem, \{target} && mem_mem_inj(f, m1', m2'))",
    seq([gens, @tactics.disch_then(inj => @tactics.disch_then(source => @tactics.disch_then(no_overlap =>
      @tactics.disch_then(map1 => {
        let target_range = inj_match(thm("mem_range_perm_inj"), [inj, mp("mem_range_perm_drop_1", source), map1])
        let exists = @bool.ispec(tm("(p : Permission)"), mp("mem_range_perm_drop_2", target_range))
        seq([@tactics.mp_tac(exists), meson([inj_match(mapped_result, [inj, source, no_overlap, map1])])])
      }))))]),
  )
}

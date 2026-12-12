// CompCert's common/Memory.v (v3.18), different_pointers_inject through
// aligned_area_inject. For intersecting translated intervals the larger
// lower bound supplies a byte in both ranges, as in Intv.range_disjoint'.

///|
fn prove_memory_inject_areas() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let inj = "mem_inject(f, m1, m2)"
  let map1 = "f(b1) == SOME((b1', delta1))"
  let map2 = "f(b2) == SOME((b2', delta2))"
  let unsigned = (n : String) => "integers_unsigned((ofs" + n + " : Word[64]))"
  let shifted = (n : String) => "integers_unsigned(integers_add((ofs" + n + " : Word[64]), integers_repr(delta" + n + ")))"
  let _ = lemma(
    "mem_different_pointers_inject",
    inj_env + "∀ b1 : Positive, ∀ ofs1 : Word[64], ∀ b2 : Positive, ∀ ofs2 : Word[64], ∀ b1' : Positive, ∀ delta1 : Int, ∀ b2' : Positive, ∀ delta2 : Int, \{inj} → !(b1 == b2) → mem_valid_pointer(m1, b1, \{unsigned("1")}) → mem_valid_pointer(m1, b2, \{unsigned("2")}) → \{map1} → \{map2} → !(b1' == b2') || !(\{shifted("1")} == \{shifted("2")})",
    seq([
      gens, rw([thm("mem_valid_pointer")]), @tactics.repeat_tac(@tactics.disch_tac),
      have("\{shifted("1")} == \{unsigned("1")} + delta1", meson([thm("mem_address_inject")])),
      have("\{shifted("2")} == \{unsigned("2")} + delta2", meson([thm("mem_address_inject")])),
      asm_rw([]), meson([thm("mem_inject_no_overlap"), thm("mem_perm_cur_max")]),
    ]),
  )
  let sep = (a : String, b : String) =>
    "!(b1 == b2) || " + a + " == " + b + " || " + a + " + sz <= " + b + " || " + b + " + sz <= " + a
  let x = "max((ofs1 : Int) + delta1, (ofs2 : Int) + delta2)"
  let overlap = int_arith_rule(
    "∀ a : Int, ∀ b : Int, ∀ d : Int, ∀ e : Int, ∀ n : Int, n > int_of_num(0) → !(a + d + n <= b + e) → !(b + e + n <= a + d) → (a <= max(a+d,b+e) - d && max(a+d,b+e) - d < a+n) && (b <= max(a+d,b+e) - e && max(a+d,b+e) - e < b+n)",
  )
  let cancel = int_arith_rule("∀ x : Int, ∀ d : Int, x - d + d == x")
  let _ = lemma(
    "mem_disjoint_or_equal_inject",
    inj_env + "∀ b1 : Positive, ∀ b1' : Positive, ∀ delta1 : Int, ∀ b2 : Positive, ∀ b2' : Positive, ∀ delta2 : Int, ∀ ofs1 : Int, ∀ ofs2 : Int, ∀ sz : Int, \{inj} → \{map1} → \{map2} → mem_range_perm(m1, b1, ofs1, ofs1 + sz, Max, Nonempty) → mem_range_perm(m1, b2, ofs2, ofs2 + sz, Max, Nonempty) → sz > int_of_num(0) → (\{sep("ofs1", "ofs2")}) → !(b1' == b2') || ofs1 + delta1 == ofs2 + delta2 || ofs1 + delta1 + sz <= ofs2 + delta2 || ofs2 + delta2 + sz <= ofs1 + delta1",
    seq([
      gens, @tactics.disch_then(h => @tactics.disch_then(first => @tactics.disch_then(second => seq([
        @tactics.disch_then(r1 => @tactics.disch_then(r2 => seq([
          @tactics.disch_tac,
          @tactics.thenl(@class.asm_cases_tac(tm("(b1 : Positive) == b2")), @list.List([
            seq([
              @tactics.mp_tac(first), @tactics.mp_tac(second), asm_rw([]),
              @tactics.disch_then(s => rw([s, @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")])),
              strip(), subst_vars(), asm_int_arith(),
            ]),
            seq([
              @tactics.disch_then(_ => @tactics.all_tac),
              @tactics.thenl(@class.asm_cases_tac(tm("(b1' : Positive) == b2'")), @list.List([
                seq([
                  @tactics.try_tac(@tactics.disj2_tac), @tactics.try_tac(@tactics.disj2_tac),
                  @class.asm_cases_tac(tm("(ofs1 : Int) + delta1 + sz <= ofs2 + delta2")), asm_rw([]),
                  @class.asm_cases_tac(tm("(ofs2 : Int) + delta2 + sz <= ofs1 + delta1")), asm_rw([]),
                  have("((ofs1 : Int) <= \{x} - delta1 && \{x} - delta1 < ofs1 + sz) && ((ofs2 : Int) <= \{x} - delta2 && \{x} - delta2 < ofs2 + sz)", meson([overlap])),
                  @tactics.pop_assum(inter => {
                    let p1 = @drule.match_mp(@simp.rewrite_rule(ths([thm("mem_range_perm")]))(r1))(@bool.conjunct1(inter))
                    let p2 = @drule.match_mp(@simp.rewrite_rule(ths([thm("mem_range_perm")]))(r2))(@bool.conjunct2(inter))
                    return @tactics.first_assum(diff => {
                      let disjoint = inj_match(thm("mem_inject_no_overlap"), [h, diff, first, second, p1, p2])
                      seq([@tactics.mp_tac(disjoint), asm_rw([cancel])])
                    })
                  }),
                ]),
                asm_rw([]),
              ])),
            ]),
          ])),
        ]))),
      ])))),
    ]),
  )
  let allowed = "al == int_of_num(1) || al == int_of_num(2) || al == int_of_num(4) || al == int_of_num(8)"
  let fixed = @tactics.prove(
    tm("∀ al : Int, (\{allowed}) → min_safe_alignment(al) == al"),
    seq([strip(), subst_vars(), rw([thm("min_safe_alignment")]), @tactics.conv_tac(@int.int_reduce_conv)]),
  )
  let positive = int_arith_rule("∀ al : Int, (\{allowed}) → int_of_num(0) < al")
  let div_le = @tactics.prove(
    tm("∀ a : Int, ∀ b : Int, int_of_num(0) < a → b > int_of_num(0) → divides(a, b) → a <= b"),
    seq([gens, @tactics.disch_tac, @tactics.disch_tac, @tactics.disch_then(d => @tactics.mp_tac(@drule.match_mp(@int.thm("INT_DIVIDES_LE"))(d))), asm_int_arith()]),
  )
  let _ = lemma(
    "mem_aligned_area_inject",
    inj_env + "∀ b : Positive, ∀ ofs : Int, ∀ al : Int, ∀ sz : Int, ∀ b' : Positive, ∀ delta : Int, \{inj} → (\{allowed}) → sz > int_of_num(0) → divides(al, sz) → mem_range_perm(m1, b, ofs, ofs + sz, Cur, Nonempty) → divides(al, ofs) → f(b) == SOME((b', delta)) → divides(al, ofs + delta)",
    seq([
      gens, @tactics.disch_then(h => @tactics.assume_tac(inj_match(thm("mem_mi_align"), [@drule.match_mp(thm("mem_mi_inj"))(h)]))),
      @tactics.repeat_tac(@tactics.disch_tac),
      have("(al : Int) <= sz", meson([div_le, positive])),
      have("divides((al : Int), min_safe_alignment(sz))", meson([thm("min_safe_alignment_mono"), fixed])),
      have("divides(min_safe_alignment(sz), (delta : Int))", meson([thm("mem_range_perm_cur")])),
      meson([@int.integer_rule(tm("∀ a : Int, ∀ b : Int, ∀ d : Int, ∀ x : Int, divides(a, b) && divides(b, d) && divides(a, x) → divides(a, x + d)"))]),
    ]),
  )
}

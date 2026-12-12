// CompCert's common/Memory.v (v3.18), address and pointer validity under
// injections. Ptrofs uses Word[64]. mem_representable_cur derives the
// Max/Nonempty premises of mi_representable from either current permission.
// mem_address_delta_repr spells out Coq's bounds for the encoded delta.

///|
fn prove_memory_inject_pointers() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let repr = @tactics.prove(
    tm("∀ x : Int, int_of_num(0) <= x && x <= \{ptr_max} → integers_unsigned((integers_repr(x) : Word[64])) == x"),
    seq([strip(), @tactics.match_mp_tac(thm("integers_unsigned_repr")), asm_rw([@words.thm("DIMINDEX_64")])]),
  )
  let uint = @bool.gen_all(@simp.rewrite_rule(ths([@words.thm("DIMINDEX_64")]))(@bool.ispec(tm("(ofs : Word[64])"), thm("integers_unsigned_range_2"))))
  let inj = "mem_inject(f, m1, m2)"
  let block = "f(b1) == SOME((b2, delta))"
  let ptrs = "∀ b1 : Positive, ∀ ofs1 : Word[64], ∀ b2 : Positive, ∀ delta : Int, "
  let u = "integers_unsigned((ofs1 : Word[64]))"
  let translated = "integers_unsigned(integers_add((ofs1 : Word[64]), integers_repr(delta)))"
  let cur = (ofs : String) => "mem_perm(m1, b1, \{ofs}, Cur, p)"
  let near = "\{cur(u)} || \{cur(u + " - int_of_num(1)")}"
  let bounds = "delta >= int_of_num(0) && int_of_num(0) <= \{u} + delta && \{u} + delta <= \{ptr_max}"
  let usable = lemma(
    "mem_representable_cur",
    inj_env + ptrs + "∀ p : Permission, \{inj} → \{near} → \{block} → \{bounds}",
    seq([
      gens, @tactics.disch_then(h => @tactics.assume_tac(@drule.match_mp(thm("mem_mi_representable"))(h))),
      @tactics.disch_tac, @tactics.disch_tac,
      @tactics.first_assum(h => @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(h))),
      @tactics.exists_tac(tm("(b1 : Positive)")), @tactics.exists_tac(tm("(b2 : Positive)")),
      asm_rw([]), meson([thm("mem_perm_cur_max"), thm("mem_perm_implies"), thm("perm_order_rules")]),
    ]),
  )
  let delta_repr = lemma(
    "mem_address_delta_repr",
    "∀ ofs1 : Word[64], ∀ delta : Int, \{bounds} → integers_unsigned((integers_repr(delta) : Word[64])) == delta",
    seq([strip(), @tactics.match_mp_tac(repr), @tactics.mp_tac(@bool.ispec(tm("(ofs1 : Word[64])"), uint)), asm_int_arith()]),
  )
  let gen = lemma(
    "mem_address_inject_gen",
    inj_env + ptrs + "∀ p : Permission, \{inj} → \{near} → \{block} → \{translated} == \{u} + delta",
    seq([
      gens, @tactics.disch_tac, @tactics.disch_tac, @tactics.disch_tac,
      have(bounds, meson([usable])),
      @tactics.pop_assum(h => seq([@tactics.assume_tac(@drule.match_mp(delta_repr)(h)), @tactics.strip_assume_tac(h)])),
      asm_simp([thm("integers_add_unsigned"), repr]),
    ]),
  )
  let addr = lemma(
    "mem_address_inject",
    inj_env + ptrs + "∀ p : Permission, \{inj} → \{cur(u)} → \{block} → \{translated} == \{u} + delta",
    meson([gen]),
  )
  let _ = lemma(
    "mem_address_inject_1",
    inj_env + ptrs + "∀ p : Permission, \{inj} → \{cur(u + " - int_of_num(1)")} → \{block} → \{translated} == \{u} + delta",
    meson([gen]),
  )
  let valid = "mem_valid_access(m1, chunk, b1, \{u}, Nonempty)"
  let addr_va = lemma(
    "mem_address_inject'",
    inj_env + "∀ chunk : Memory_chunk, " + ptrs + "\{inj} → \{valid} → \{block} → \{translated} == \{u} + delta",
    meson([addr, thm("mem_valid_access_perm")]),
  )
  let end = "\{u} + size_chunk(chunk) - int_of_num(1)"
  let below = lemma(
    "mem_address_inject_below",
    inj_env + "∀ chunk : Memory_chunk, " + ptrs + "\{inj} → \{valid} → \{u} + size_chunk(chunk) <= two_power_nat(64) → \{block} → \{translated} + size_chunk(chunk) <= two_power_nat(64)",
    seq([
      strip(), have("\{translated} == \{u} + delta", meson([addr_va])), asm_rw([]),
      have("int_of_num(0) <= (\{end}) && (\{end}) <= \{ptr_max}", seq([
        @tactics.mp_tac(@bool.ispec(tm("(ofs1 : Word[64])"), uint)),
        @tactics.mp_tac(@bool.ispec(tm("(chunk : Memory_chunk)"), thm("size_chunk_pos"))),
        int_arith_from_bound("\{u} + size_chunk(chunk) <= two_power_nat(64)"),
      ])),
      have("integers_unsigned((integers_repr(\{end}) : Word[64])) == (\{end})", asm_simp([repr])),
      have("mem_perm(m1, b1, (\{end}), Cur, Nonempty)", meson([
        thm("mem_valid_access"), thm("mem_range_perm"), thm("size_chunk_pos"),
        int_arith_rule("∀ x : Int, ∀ s : Int, s > int_of_num(0) → x <= x + s - int_of_num(1) && x + s - int_of_num(1) < x + s"),
      ])),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("(f : \{injection_type})"), tm("(m1 : Mem)"), tm("(m2 : Mem)"), tm("(b1 : Positive)"),
        tm("(integers_repr(\{end}) : Word[64])"), tm("(b2 : Positive)"), tm("(delta : Int)"), tm("Nonempty")]), usable)),
      asm_rw([]), int_arith(),
    ]),
  )
  let args = "∀ b : Positive, ∀ ofs : Word[64], ∀ b' : Positive, ∀ delta : Int, "
  let weak = "mem_weak_valid_pointer(m1, b, integers_unsigned(ofs))"
  let map = "f(b) == SOME((b', delta))"
  let sum = "integers_unsigned(ofs) + integers_unsigned((integers_repr(delta) : Word[64]))"
  let no_overflow = lemma(
    "mem_weak_valid_pointer_inject_no_overflow",
    inj_env + args + "\{inj} → \{weak} → \{map} → int_of_num(0) <= \{sum} && \{sum} <= \{ptr_max}",
    seq([
      gens, rw([thm("mem_weak_valid_pointer"), thm("mem_valid_pointer")]),
      @tactics.disch_tac, @tactics.disch_tac, @tactics.disch_tac,
      have("delta >= int_of_num(0) && int_of_num(0) <= integers_unsigned((ofs : Word[64])) + delta && integers_unsigned(ofs) + delta <= \{ptr_max}", meson([usable])),
      @tactics.pop_assum(h => seq([@tactics.assume_tac(@drule.match_mp(delta_repr)(h)), @tactics.strip_assume_tac(h)])),
      asm_rw([]),
    ]),
  )
  let _ = lemma(
    "mem_valid_pointer_inject_no_overflow",
    inj_env + args + "\{inj} → mem_valid_pointer(m1, b, integers_unsigned(ofs)) → \{map} → int_of_num(0) <= \{sum} && \{sum} <= \{ptr_max}",
    meson([no_overflow, thm("mem_valid_pointer_implies")]),
  )
  for kind in ["valid_pointer", "weak_valid_pointer"] {
    let pred = "mem_" + kind
    let _ = lemma(
      pred + "_inject_val",
      inj_env + "∀ b : Positive, ∀ ofs : Word[64], ∀ b' : Positive, ∀ ofs' : Word[64], \{inj} → \{pred}(m1, b, integers_unsigned(ofs)) → val_inject(f, Vptr(b, ofs), Vptr(b', ofs')) → \{pred}(m2, b', integers_unsigned(ofs'))",
      seq([
        rw([thm("val_inject_ptr_l"), @ind_types.injectivity("val")]), strip(), subst_vars(),
        have("integers_unsigned(integers_add((ofs : Word[64]), integers_repr((delta : Int)))) == integers_unsigned(ofs) + delta",
          meson([gen, thm("mem_weak_valid_pointer"), thm("mem_valid_pointer")])),
        asm_rw([]), meson([thm(pred + "_inject")]),
      ]),
    )
  }
  let loadv = thm("mem_loadv")
  let _ = lemma(
    "mem_loadv_inject",
    inj_env + "∀ chunk : Memory_chunk, ∀ a1 : Val, ∀ a2 : Val, ∀ v1 : Val, \{inj} → mem_loadv(chunk, m1, a1) == SOME(v1) → val_inject(f, a1, a2) → (∃ v2 : Val, mem_loadv(chunk, m2, a2) == SOME(v2) && val_inject(f, v1, v2))",
    seq([
      gens, @tactics.disch_tac, @tactics.struct_cases_tac(@bool.ispec(tm("(a1 : Val)"), @ind_types.cases("val"))),
      rw([loadv, @ind_types.distinctness("option"), thm("val_inject_ptr_l")]),
      @class.cond_cases_tac, asm_rw([@ind_types.distinctness("option")]), strip(), subst_vars(),
      have("mem_valid_access(m1, chunk, (a0 : Positive), integers_unsigned((a1' : Word[64])), Nonempty)",
        meson([thm("mem_load_valid_access"), thm("mem_valid_access_implies"), thm("perm_order_rules")])),
      have("integers_unsigned(integers_add((a1' : Word[64]), integers_repr((delta : Int)))) + size_chunk(chunk) <= two_power_nat(64)", meson([below])),
      have("integers_unsigned(integers_add((a1' : Word[64]), integers_repr((delta : Int)))) == integers_unsigned(a1') + delta", meson([addr_va])),
      asm_rw([]), meson([thm("mem_load_inject")]),
    ]),
  )
}

///|
/// Add just the named arithmetic hypothesis to a goal for INT_ARITH.
fn int_arith_from_bound(bound : String) -> @tactics.Tactic raise {
  let p = tm(bound)
  seq([@tactics.undisch_tac(p), int_arith()])
}

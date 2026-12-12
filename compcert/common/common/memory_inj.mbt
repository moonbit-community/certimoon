// CompCert's common/Memory.v (v3.18), generic injections. The record
// mem_inj lives in Prop and is a conjunction in HOL. Its three projections
// keep their Coq names. Offsets are mathematical integers, including the
// translation delta. mem_getN_inj relates lists of Memval byte by byte.
// This block covers the record, non-overlap and preservation of reads.
// Preservation by updates (setN_inj through drop_outside_inj) follows.

///|
let injection_type : String = "(Positive) -> Option[(Positive, Int)]"

///|
let inj_env : String = "∀ f : \{injection_type}, ∀ m1 : Mem, ∀ m2 : Mem, "

///|
let inj_perm_field : String = "(∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, f(b1) == SOME((b2, delta)) → mem_perm(m1, b1, ofs, k, p) → mem_perm(m2, b2, ofs + delta, k, p))"

///|
let inj_align_field : String = "(∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int, ∀ ofs : Int, ∀ sz : Int, ∀ p : Permission, f(b1) == SOME((b2, delta)) → sz > int_of_num(0) → mem_range_perm(m1, b1, ofs, ofs + sz, Max, p) → divides(min_safe_alignment(sz), delta))"

///|
let inj_memval_field : String = "(∀ b1 : Positive, ∀ ofs : Int, ∀ b2 : Positive, ∀ delta : Int, f(b1) == SOME((b2, delta)) → mem_perm(m1, b1, ofs, Cur, Readable) → memval_inject(f, zmap_get(ofs, pmap_get(b1, mem_contents(m1))), zmap_get(ofs + delta, pmap_get(b2, mem_contents(m2)))))"

///|
fn define_memory_inj() -> Unit raise {
  let _ = def("mem_mem_inj", inj_env + "mem_mem_inj(f, m1, m2) == (\{inj_perm_field} && \{inj_align_field} && \{inj_memval_field})")
  let _ = def(
    "mem_meminj_no_overlap",
    "∀ f : \{injection_type}, ∀ m : Mem, mem_meminj_no_overlap(f, m) == (∀ b1 : Positive, ∀ b1' : Positive, ∀ delta1 : Int, ∀ b2 : Positive, ∀ b2' : Positive, ∀ delta2 : Int, ∀ ofs1 : Int, ∀ ofs2 : Int, !(b1 == b2) → f(b1) == SOME((b1', delta1)) → f(b2) == SOME((b2', delta2)) → mem_perm(m, b1, ofs1, Max, Nonempty) → mem_perm(m, b2, ofs2, Max, Nonempty) → !(b1' == b2') || !(ofs1 + delta1 == ofs2 + delta2))",
  )
}

///|
fn prove_memory_inj() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let inj = thm("mem_mem_inj")
  let project = (pick : (@kernel.Thm) -> @kernel.Thm raise) => seq([
    gens, rw([inj]), @tactics.disch_then(h => @tactics.accept_tac(pick(h))),
  ])
  let rec_hyp = inj_env + "mem_mem_inj(f, m1, m2) → "
  let mi_perm = lemma("mem_mi_perm", rec_hyp + inj_perm_field, project(@bool.conjunct1))
  let mi_align = lemma("mem_mi_align", rec_hyp + inj_align_field, project(h => @bool.conjunct1(@bool.conjunct2(h))))
  let mi_memval = lemma("mem_mi_memval", rec_hyp + inj_memval_field, project(h => @bool.conjunct2(@bool.conjunct2(h))))
  let perm_inj = lemma(
    "mem_perm_inj",
    inj_env + "∀ b1 : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, ∀ b2 : Positive, ∀ delta : Int, mem_mem_inj(f, m1, m2) → mem_perm(m1, b1, ofs, k, p) → f(b1) == SOME((b2, delta)) → mem_perm(m2, b2, ofs + delta, k, p)",
    meson([mi_perm]),
  )
  let range = thm("mem_range_perm")
  let range_inj = lemma(
    "mem_range_perm_inj",
    inj_env + "∀ b1 : Positive, ∀ lo : Int, ∀ hi : Int, ∀ k : Perm_kind, ∀ p : Permission, ∀ b2 : Positive, ∀ delta : Int, mem_mem_inj(f, m1, m2) → mem_range_perm(m1, b1, lo, hi, k, p) → f(b1) == SOME((b2, delta)) → mem_range_perm(m2, b2, lo + delta, hi + delta, k, p)",
    seq([
      rw([range]), gens, @tactics.disch_tac, @tactics.disch_tac, @tactics.disch_tac,
      @tactics.x_gen_tac(tm("(y : Int)")), @tactics.disch_tac,
      have("mem_perm(m1, b1, (y : Int) - delta, k, p)", seq([
        @tactics.first_assum(h => @tactics.match_mp_tac(h)),
        @tactics.pop_assum(h => @tactics.mp_tac(h)), int_arith(),
      ])),
      have("mem_perm(m2, b2, ((y : Int) - delta) + delta, k, p)", meson([perm_inj])),
      @tactics.pop_assum(h => @tactics.mp_tac(h)), rw([@int.thm("INT_SUB_ADD")]),
    ]),
  )
  let commute = int_arith_rule("∀ x : Int, ∀ d : Int, ∀ n : Int, (x + d) + n == (x + n) + d")
  let va = thm("mem_valid_access")
  let valid_inj = lemma(
    "mem_valid_access_inj",
    inj_env + "∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int, ∀ chunk : Memory_chunk, ∀ ofs : Int, ∀ p : Permission, mem_mem_inj(f, m1, m2) → f(b1) == SOME((b2, delta)) → mem_valid_access(m1, chunk, b1, ofs, p) → mem_valid_access(m2, chunk, b2, ofs + delta, p)",
    seq([
      gens, rw([va]), @tactics.disch_tac, @tactics.disch_tac, @tactics.strip_tac,
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([@simp.once_rewrite_tac(ths([commute])), meson([range_inj])]),
        seq([
          have("mem_range_perm(m1, b1, ofs, ofs + size_chunk(chunk), Max, p)", meson([thm("mem_range_perm_max")])),
          have("divides(min_safe_alignment(size_chunk(chunk)), (delta : Int))", meson([mi_align, thm("size_chunk_pos")])),
          have("divides(align_chunk(chunk), min_safe_alignment(size_chunk(chunk)))", meson([thm("min_safe_alignment_sound"), @int.thm("INT_LE_REFL")])),
          meson([@int.integer_rule(tm("∀ a : Int, ∀ b : Int, ∀ d : Int, ∀ x : Int, divides(a, x) && divides(a, b) && divides(b, d) → divides(a, x + d)"))]),
        ]),
      ])),
    ]),
  )
  let rel = "(x : Memval) => (y : Memval) => memval_inject(f, x, y)"
  let get = (n : String, ofs : String, m : String, b : String) => "mem_getN(\{n}, \{ofs}, pmap_get(\{b}, mem_contents(\{m})))"
  let block = "∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int, "
  let mapping = "f(b1) == SOME((b2, delta))"
  let getN = lemma(
    "mem_getN_inj",
    inj_env + block + "mem_mem_inj(f, m1, m2) → \{mapping} → (∀ n : Num, ∀ ofs : Int, mem_range_perm(m1, b1, ofs, ofs + int_of_num(n), Cur, Readable) → list_forall2(\{rel}, \{get("n", "ofs", "m1", "b1")}, \{get("n", "ofs + delta", "m2", "b2")}))",
    seq([
      gens, @tactics.disch_then(h => @tactics.assume_tac(@drule.match_mp(mi_memval)(h))), @tactics.disch_tac,
      @nums.induct_tac, rw([thm("mem_getN"), @bool.conjunct1(thm("list_forall2_rules")), @equal.gsym(@int.thm("INT_OF_NUM_SUC"))]),
      @tactics.gen_tac, @tactics.disch_tac,
      @tactics.match_mp_tac(@bool.conjunct2(thm("list_forall2_rules"))), rw([]),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        meson([range, int_arith_rule("∀ x : Int, ∀ n : Num, x <= x && x < x + (int_of_num(n) + int_of_num(1))")]),
        seq([
          @simp.once_rewrite_tac(ths([int_arith_rule("∀ x : Int, ∀ d : Int, x + d + int_of_num(1) == x + int_of_num(1) + d")])),
          @tactics.first_assum(h => @tactics.match_mp_tac(h)), rw([range]),
          meson([range, int_arith_rule("∀ x : Int, ∀ n : Int, ∀ y : Int, x + int_of_num(1) <= y && y < x + int_of_num(1) + n → x <= y && y < x + (n + int_of_num(1))")]),
        ]),
      ])),
    ]),
  )
  let _ = lemma(
    "mem_load_inj",
    inj_env + "∀ chunk : Memory_chunk, ∀ b1 : Positive, ∀ ofs : Int, ∀ b2 : Positive, ∀ delta : Int, ∀ v1 : Val, mem_mem_inj(f, m1, m2) → mem_load(chunk, m1, b1, ofs) == SOME(v1) → \{mapping} → (∃ v2 : Val, mem_load(chunk, m2, b2, ofs + delta) == SOME(v2) && val_inject(f, v1, v2))",
    seq([
      gens, @tactics.disch_tac, @tactics.disch_then(h => seq([
        @tactics.assume_tac(@drule.match_mp(thm("mem_load_valid_access"))(h)),
        @tactics.subst1_tac(@drule.match_mp(thm("mem_load_result"))(h)),
      ])), @tactics.disch_tac,
      @tactics.exists_tac(tm("decode_val(chunk, \{get("size_chunk_nat(chunk)", "ofs + delta", "m2", "b2")})")),
      have("mem_valid_access(m2, chunk, b2, ofs + delta, Readable)", meson([valid_inj])),
      asm_rw([thm("mem_load")]), @tactics.match_mp_tac(thm("decode_val_inject")),
      meson([getN, va, thm("size_chunk_conv")]),
    ]),
  )
  let _ = lemma(
    "mem_loadbytes_inj",
    inj_env + "∀ len : Int, ∀ b1 : Positive, ∀ ofs : Int, ∀ b2 : Positive, ∀ delta : Int, ∀ bytes1 : List[Memval], mem_mem_inj(f, m1, m2) → mem_loadbytes(m1, b1, ofs, len) == SOME(bytes1) → \{mapping} → (∃ bytes2 : List[Memval], mem_loadbytes(m2, b2, ofs + delta, len) == SOME(bytes2) && list_forall2(\{rel}, bytes1, bytes2))",
    seq([
      gens, @tactics.disch_tac, rw([thm("mem_loadbytes")]),
      @class.asm_cases_tac(tm("mem_range_perm(m1, b1, ofs, ofs + len, Cur, Readable)")),
      asm_rw([@ind_types.distinctness("option"), @ind_types.injectivity("option")]), strip(), subst_vars(),
      have("mem_range_perm(m2, b2, ofs + delta, (ofs + delta) + len, Cur, Readable)",
        seq([@simp.once_rewrite_tac(ths([commute])), meson([range_inj])])),
      @tactics.exists_tac(tm(get("z_to_nat(len)", "ofs + delta", "m2", "b2"))), asm_rw([]),
      @tactics.thenl(@class.asm_cases_tac(tm("int_of_num(0) <= (len : Int)")), @list.List([
        seq([
          have("mem_range_perm(m1, b1, ofs, ofs + int_of_num(z_to_nat(len)), Cur, Readable)", asm_simp([thm("Z2Nat_id")])),
          meson([getN]),
        ]),
        seq([
          have("(len : Int) <= int_of_num(0)", meson([int_arith_rule("∀ n : Int, !(int_of_num(0) <= n) → n <= int_of_num(0)")])),
          asm_simp([@lib.thm("Z_to_nat_neg"), thm("mem_getN"), @bool.conjunct1(thm("list_forall2_rules"))]),
        ]),
      ])),
    ]),
  )
}

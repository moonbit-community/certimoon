// CompCert's common/Events.v (v3.18), maximum permissions and readonly
// locations. Allocation followed by a write to the freshly allocated
// block preserves every location of the original memory.

///|
fn prove_external_call_memory() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let by = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let yes = "∀ ge : Senv, ∀ chunk : Memory_chunk, ∀ m1 : Mem, ∀ b : Positive, ∀ ofs : Word[64], ∀ v : Val, ∀ t : List[Event], ∀ m2 : Mem, volatile_store(ge, chunk, m1, b, ofs, v, t, m2) → "
  let perm = lemma(
    "volatile_store_perm", yes + "(∀ b' : Positive, ∀ p : Int, ∀ k : Perm_kind, ∀ prm : Permission, mem_perm(m2, b', p, k, prm) → mem_perm(m1, b', p, k, prm))",
    seq([
      rw([thm("volatile_store_cases")]), strip(), subst_vars(), asm_rw([]),
      meson([thm("mem_storev_store"), thm("mem_perm_store_2")]),
    ]),
  )
  let abs = (field : String) => ["external_functions", "inline_assembly"].map(name =>
    @bool.gen_all(@drule.match_mp(thm(field))(@bool.spec_all(thm(name + "_properties")))))
  let args = "∀ ef : External_function, " + extcall_arguments
  let runs = "external_call(ef, ge, vargs, m1, t, vres, m2)"
  let _ = lemma(
    "external_call_max_perm", args + "∀ b : Positive, ∀ ofs : Int, ∀ prm : Permission, \{runs} → mem_valid_block(m1, b) → mem_perm(m2, b, ofs, Max, prm) → mem_perm(m1, b, ofs, Max, prm)",
    seq([
      gens, split_external_call(), rw(external_sem_cases()), strip(), subst_vars(), asm_rw([]),
      @tactics.try_tac(@tactics.first_assum(h => seq([
        @tactics.assume_tac(by("mem_perm_alloc_4", h)), @tactics.assume_tac(by("mem_fresh_block_alloc", h)),
      ]))),
      meson([perm, thm("mem_perm_free_3"), thm("mem_perm_storebytes_2"), thm("mem_perm_store_2"), thm("mem_valid_not_valid_diff")] + abs("ec_max_perm")),
    ]),
  )
  let ro = "loc_not_writable(m1)"
  let uc = "mem_unchanged_on(\{ro}, m1, m2)"
  let read = "∀ b : Positive, ∀ ofs : Int, ∀ n : Int, ∀ bytes : List[Memval], "
  let need = "mem_valid_block(m1, b) → mem_loadbytes(m2, b, ofs, n) == SOME(bytes) → (∀ i : Int, ofs <= i && i < ofs + n → !mem_perm(m1, b, i, Max, Writable)) → mem_loadbytes(m1, b, ofs, n) == SOME(bytes)"
  let unchanged = lemma(
    "unchanged_on_readonly", "∀ m1 : Mem, ∀ m2 : Mem, \{uc} → (\{read}\{need})",
    seq([gens, @tactics.disch_then(h => meson([@simp.rewrite_rule(ths([thm("loc_not_writable")]))(by("mem_loadbytes_unchanged_on_1", h))]))]),
  )
  let store = lemma(
    "volatile_store_readonly", yes + uc,
    seq([
      gens, @tactics.disch_then(h => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("volatile_store_cases")]))(h))),
      subst_vars(), rw([thm("mem_unchanged_on_refl")]),
      @tactics.first_assum(h => seq([
        @tactics.match_mp_tac(by("mem_storev_unchanged_on", h)), rw([thm("loc_not_writable")]),
        meson([@simp.rewrite_rule(ths([thm("mem_valid_access"), thm("mem_range_perm")]))(by("mem_store_valid_access_3", by("mem_storev_store", h))), thm("mem_perm_cur_max")]),
      ])),
    ]),
  )
  let bytes = lemma(
    "extcall_storebytes_readonly",
    "∀ m1 : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ bytes : List[Memval], ∀ m2 : Mem, mem_storebytes(m1, b, ofs, bytes) == SOME(m2) → \{uc}",
    seq([gens, @tactics.disch_then(h => seq([
      @tactics.match_mp_tac(by("mem_storebytes_unchanged_on", h)), rw([thm("loc_not_writable")]),
      meson([@simp.rewrite_rule(ths([thm("mem_range_perm")]))(by("mem_storebytes_range_perm", h)), thm("mem_perm_cur_max")]),
    ]))]),
  )
  let free = lemma(
    "extcall_free_readonly",
    "∀ m1 : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ m2 : Mem, mem_free(m1, b, lo, hi) == SOME(m2) → \{uc}",
    seq([gens, @tactics.disch_then(h => seq([
      @tactics.match_mp_tac(by("mem_free_unchanged_on", h)), rw([thm("loc_not_writable")]),
      meson([@simp.rewrite_rule(ths([thm("mem_range_perm")]))(by("mem_free_range_perm", h)), thm("mem_perm_implies"), thm("perm_order_rules"), thm("mem_perm_cur_max")]),
    ]))]),
  )
  let nofresh = "((id : Positive) => (i : Int) => !(id == b))"
  let malloc = lemma(
    "extcall_alloc_store_unchanged",
    "∀ pred : (Positive, Int) -> Bool, ∀ m : Mem, ∀ lo : Int, ∀ hi : Int, ∀ m1 : Mem, ∀ b : Positive, ∀ chunk : Memory_chunk, ∀ ofs : Int, ∀ v : Val, ∀ m2 : Mem, mem_alloc(m, lo, hi) == (m1, b) → mem_store(chunk, m1, b, ofs, v) == SOME(m2) → mem_unchanged_on(pred, m, m2)",
    seq([gens, @tactics.disch_then(al => @tactics.disch_then(st => seq([
      have("mem_unchanged_on(\{nofresh}, (m1 : Mem), (m2 : Mem))", seq([@tactics.match_mp_tac(by("mem_store_unchanged_on", st)), rw([])])),
      have("mem_unchanged_on(\{nofresh}, (m : Mem), (m2 : Mem))", meson([by("mem_alloc_unchanged_on", al), thm("mem_unchanged_on_trans")])),
      @tactics.first_assum(h => @tactics.match_mp_tac(by("mem_unchanged_on_implies", h))),
      meson([thm("mem_valid_not_valid_diff"), by("mem_fresh_block_alloc", al)]),
    ])))]),
  )
  let _ = lemma(
    "external_call_readonly", args + read + "\{runs} → \{need}",
    seq([
      gens, split_external_call(), rw(external_sem_cases()), strip(), subst_vars(), asm_rw([]),
      meson([unchanged, store, bytes, free, malloc] + abs("ec_readonly")),
    ]),
  )
}

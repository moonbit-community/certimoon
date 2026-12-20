// Derived memory properties from Cminorgenproof.v, lines 84–146.
// See cminorgen.mbt for the license.

///|
fn prove_cminorgen_memory() -> Unit raise {
  let blocks = "List[((Positive, Int), Int)]"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let match_conv = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let inj = @ind_types.injectivity("option")
  let dis = @ind_types.distinctness("option")
  let free = thm("mem_free_list")
  let m = "∀ m : Mem, ∀ m' : Mem, "
  let block_args = "∀ b : Positive, ∀ lo : Int, ∀ hi : Int, "
  let freed = "mem_free_list(m, l) == SOME(m')"
  lemma("cminorgen_nextblock_storev",
    (
      #|∀ chunk : Memory_chunk, ∀ m : Mem, ∀ addr : Val, ∀ v : Val, ∀ m' : Mem,
      #|mem_storev(chunk, m, addr, v) == SOME(m') → mem_nextblock(m') == mem_nextblock(m)
    ),
    seq([
      gens, cases_on("addr", "Val", "val"), rw([thm("mem_storev")]), match_conv,
      rw([dis]), @class.cond_cases_tac, rw([dis]),
      @tactics.disch_then(h => @tactics.accept_tac(@drule.match_mp(thm("mem_nextblock_store"))(h))),
    ]))
  lemma("cminorgen_free_list_cons",
    "∀ l : \{blocks}, " + m + block_args + (
      #| (mem_free_list(m, CONS(((b, lo), hi), l)) == SOME(m')) ==
      #|   (∃ m1 : Mem, mem_free(m, b, lo, hi) == SOME(m1) && mem_free_list(m1, l) == SOME(m'))
    ),
    seq([
      gens, rw([free]), match_conv,
      @tactics.struct_cases_tac(@bool.ispec(
        @common.tm("mem_free((m : Mem), (b : Positive), (lo : Int), (hi : Int))"),
        @ind_types.cases("option"))),
      match_conv, rw([dis, inj]), @meson.meson_tac(@list.List([])),
    ]))
  let induction = @tactics.match_mp_tac(@ind_types.thm("list_INDUCT"))
  let unfold = rw([@pair.thm("FORALL_PAIR_THM"), @bool.conjunct1(free),
    thm("cminorgen_free_list_cons"), inj, @lists.thm("MEM")])
  let args = "∀ l : \{blocks}, " + m + "\{freed} → "
  lemma("cminorgen_nextblock_freelist",
    args + "mem_nextblock(m') == mem_nextblock(m)",
    seq([
      induction, unfold, strip, subst_vars(), rw([]),
      @tactics.first_assum(h => @tactics.assume_tac(@drule.match_mp(thm("mem_nextblock_free"))(h))),
      @meson.asm_meson_tac(@list.List([])),
    ]))
  lemma("cminorgen_perm_freelist",
    args + (
      #|(∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission,
      #|  mem_perm(m', b, ofs, k, p) → mem_perm(m, b, ofs, k, p))
    ),
    seq([
      induction, unfold, strip, subst_vars(), @simp.asm_rewrite_tac(@list.List([])),
      @tactics.first_assum(h => @tactics.assume_tac(@drule.match_mp(thm("mem_perm_free_3"))(h))),
      @meson.asm_meson_tac(@list.List([])),
    ]))
  lemma("cminorgen_range_perm_free",
    (
      #|∀ m : Mem, ∀ bf : Positive, ∀ lo : Int, ∀ hi : Int, ∀ m' : Mem,
      #|mem_free(m, bf, lo, hi) == SOME(m') →
      #|  (∀ b : Positive, ∀ l : Int, ∀ h : Int, mem_range_perm(m', b, l, h, Cur, Freeable) →
      #|    mem_range_perm(m, b, l, h, Cur, Freeable))
    ),
    seq([
      gens, @tactics.disch_then(h => {
        let perm = @drule.match_mp(thm("mem_perm_free_3"))(h)
        seq([
          rw([thm("mem_range_perm")]), strip, @tactics.match_mp_tac(perm),
          @meson.asm_meson_tac(@list.List([])),
        ])
      }),
    ]))
  lemma("cminorgen_free_list_freeable",
    args + "(" + block_args + "MEM(((b, lo), hi), l) → mem_range_perm(m, b, lo, hi, Cur, Freeable))",
    seq([
      induction, unfold, rw([@pair.thm("PAIR_EQ")]), strip, subst_vars(),
      @tactics.first_assum(h => @tactics.assume_tac(@drule.match_mp(thm("mem_free_range_perm"))(h))),
      @simp.asm_rewrite_tac(@list.List([])),
      @tactics.first_assum(h => @tactics.match_mp_tac(@drule.match_mp(thm("cminorgen_range_perm_free"))(h))),
      @meson.asm_meson_tac(@list.List([])),
    ]))
  lemma("cminorgen_load_free_other",
    (
      #|∀ m : Mem, ∀ bf : Positive, ∀ lo : Int, ∀ hi : Int, ∀ m' : Mem,
      #|mem_free(m, bf, lo, hi) == SOME(m') →
      #|  (∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, !(b == bf) →
      #|    mem_load(chunk, m', b, ofs) == mem_load(chunk, m, b, ofs))
    ),
    seq([
      gens, @tactics.disch_then(h => seq([
        strip, @tactics.match_mp_tac(@drule.match_mp(thm("mem_load_free"))(h)),
        @simp.asm_rewrite_tac(@list.List([])),
      ])),
    ]))
  lemma("cminorgen_load_freelist",
    args + (
      #|(∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int,
      #|  (∀ bf : Positive, ∀ lo : Int, ∀ hi : Int, MEM(((bf, lo), hi), l) → !(bf == b)) →
      #|  mem_load(chunk, m', b, ofs) == mem_load(chunk, m, b, ofs))
    ),
    seq([
      induction, unfold, strip, subst_vars(), rw([]),
      @tactics.first_assum(h => @tactics.assume_tac(@drule.match_mp(thm("cminorgen_load_free_other"))(h))),
      @meson.asm_meson_tac(@list.List([])),
    ]))
}

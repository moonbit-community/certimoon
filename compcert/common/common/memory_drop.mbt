// CompCert's common/Memory.v (v3.18), drop_perm and section DROP.
// mem_drop_perm_wf discharges the record obligations. The helpers
// mem_drop_contents, mem_drop_access and mem_drop_perm_at expose the fields used
// by Coq's simplification. mem_range_perm_drop_iff factors the shared
// interval argument of valid_access_drop_1 and loadbytes_drop.

///|
let dropped_access : String = "pmap_set(b, ((ofs : Int) => (k : Perm_kind) => (if lo <= ofs && ofs < hi { SOME(p) } else { pmap_get(b, mem_access(m))(ofs, k) })), mem_access(m))"

///|
fn define_memory_drop() -> Unit raise {
  let _ = def(
    "mem_drop_perm",
    "∀ m : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ p : Permission, mem_drop_perm(m, b, lo, hi, p) == (if mem_range_perm(m, b, lo, hi, Cur, Freeable) { SOME(mkmem(mem_contents(m), \{dropped_access}, mem_nextblock(m))) } else { NONE })",
  )
}

///|
fn prove_memory_drop() -> Unit raise {
  let args = "∀ m : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ p : Permission, "
  let guard_perm = "mem_range_perm(m, b, lo, hi, Cur, Freeable)"
  let success = "mem_drop_perm(m, b, lo, hi, p) == SOME(m')"
  let section = args + "∀ m' : Mem, " + success + " → "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let drop = thm("mem_drop_perm")
  let perm = thm("mem_perm")
  let range = thm("mem_range_perm")
  let valid = thm("mem_valid_access")
  let option_distinct = @ind_types.distinctness("option")
  let order = thm("perm_order_rules")
  let guard_valid = @simp.rewrite_rule(ths([thm("mem_valid_block")]))(thm("mem_perm_valid_block"))
  let wf = lemma(
    "mem_drop_perm_wf",
    args + "\{guard_perm} → mem_wf(mem_contents(m), \{dropped_access}, mem_nextblock(m))",
    seq([
      gens, rw([range]), @tactics.disch_tac,
      rw([thm("mem_wf"), thm("mem_contents_default")]), @tactics.conj_tac, gens,
      @class.asm_cases_tac(tm("(b' : Positive) == b")),
      asm_simp([@lib.thm("pmap_gss"), @lib.thm("pmap_gso"), thm("mem_access_max"), thm("mem_nextblock_noaccess")]),
      @tactics.try_tac(@class.cond_cases_tac),
      asm_simp([thm("mem_perm_order''"), order, thm("mem_access_max"), thm("mem_nextblock_noaccess")]),
      meson([guard_valid]),
    ]),
  )
  let range1 = lemma(
    "mem_range_perm_drop_1", section + guard_perm,
    seq([gens, rw([drop]), @class.cond_cases_tac, asm_rw([option_distinct])]),
  )
  let _ = lemma(
    "mem_range_perm_drop_2", args + "\{guard_perm} → (∃ m' : Mem, \{success})",
    seq([strip(), asm_rw([drop]), meson([])]),
  )
  let fields = seq([
    gens, rw([drop]), @class.cond_cases_tac, asm_rw([option_distinct, @ind_types.injectivity("option")]),
    @tactics.disch_then(h => @tactics.subst1_tac(@equal.sym(h))),
    @tactics.first_assum(h => {
      let wf_at = @bool.ispecl(
        @list.List([tm("(m : Mem)"), tm("(b : Positive)"), tm("(lo : Int)"), tm("(hi : Int)"), tm("(p : Permission)")]), wf,
      )
      rw([@drule.match_mp(thm("mem_mkmem_fields"))(@drule.match_mp(wf_at)(h))])
    }),
  ])
  let next = lemma("mem_nextblock_drop", section + "mem_nextblock(m') == mem_nextblock(m)", fields)
  let contents = lemma("mem_drop_contents", section + "mem_contents(m') == mem_contents(m)", fields)
  let access = lemma("mem_drop_access", section + "mem_access(m') == \{dropped_access}", fields)
  let by_next = seq([gens, @tactics.disch_then(h => rw([thm("mem_valid_block"), @drule.match_mp(next)(h)]))])
  let _ = lemma("mem_drop_perm_valid_block_1", section + "(∀ b' : Positive, mem_valid_block(m, b') → mem_valid_block(m', b'))", by_next)
  let _ = lemma("mem_drop_perm_valid_block_2", section + "(∀ b' : Positive, mem_valid_block(m', b') → mem_valid_block(m, b'))", by_next)
  let at = lemma(
    "mem_drop_perm_at",
    section + "(∀ b' : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p' : Permission, mem_perm(m', b', ofs, k, p') == (if b' == b && lo <= ofs && ofs < hi { perm_order(p, p') } else { mem_perm(m, b', ofs, k, p') }))",
    seq([
      gens, @tactics.disch_then(h => rw([perm, @drule.match_mp(access)(h)])), gens,
      @class.asm_cases_tac(tm("(b' : Positive) == b")),
      asm_simp([@lib.thm("pmap_gss"), @lib.thm("pmap_gso")]),
      @class.cond_cases_tac, asm_rw([thm("mem_perm_order'")]),
    ]),
  )
  let by_at = seq([gens, @tactics.disch_then(h => rw([@drule.match_mp(at)(h)]))])
  let _ = lemma(
    "mem_perm_drop_1",
    section + "(∀ ofs : Int, ∀ k : Perm_kind, lo <= ofs && ofs < hi → mem_perm(m', b, ofs, k, p))",
    seq([by_at, strip(), asm_rw([order])]),
  )
  let _ = lemma(
    "mem_perm_drop_2",
    section + "(∀ ofs : Int, ∀ k : Perm_kind, ∀ p' : Permission, lo <= ofs && ofs < hi → mem_perm(m', b, ofs, k, p') → perm_order(p, p'))",
    seq([by_at, gens, @tactics.strip_tac, asm_rw([])]),
  )
  let outside = int_arith_rule("∀ lo : Int, ∀ hi : Int, ∀ x : Int, (x < lo || hi <= x) == !(lo <= x && x < hi)")
  let _ = lemma(
    "mem_perm_drop_3",
    section + "(∀ b' : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p' : Permission, !(b' == b) || ofs < lo || hi <= ofs → mem_perm(m, b', ofs, k, p') → mem_perm(m', b', ofs, k, p'))",
    seq([by_at, rw([outside]), gens, @class.cond_cases_tac, asm_rw([]), meson([])]),
  )
  let back = lemma(
    "mem_perm_drop_4",
    section + "(∀ b' : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p' : Permission, mem_perm(m', b', ofs, k, p') → mem_perm(m, b', ofs, k, p'))",
    seq([
      gens, @tactics.disch_then(h => seq([
        @tactics.assume_tac(@simp.rewrite_rule(ths([range]))(@drule.match_mp(range1)(h))),
        rw([@drule.match_mp(at)(h)]),
      ])), gens, @class.cond_cases_tac, asm_rw([]), subst_vars(),
      meson([thm("mem_perm_cur"), thm("mem_perm_implies"), @bool.conjunct1(@bool.conjunct2(order))]),
    ]),
  )
  let disjoint = (end_ : String) => "!(b' == b) || \{end_} <= lo || hi <= ofs || perm_order(p, p')"
  let range_eq = lemma(
    "mem_range_perm_drop_iff",
    section + "(∀ b' : Positive, ∀ ofs : Int, ∀ top : Int, ∀ k : Perm_kind, ∀ p' : Permission, \{disjoint("top")} → mem_range_perm(m', b', ofs, top, k, p') == mem_range_perm(m, b', ofs, top, k, p'))",
    seq([
      gens, @tactics.disch_then(h => seq([
        gens, rw([range]), @tactics.disch_tac,
        @tactics.thenl(@tactics.eq_tac, @list.List([
          meson([@drule.match_mp(back)(h)]),
          seq([
            rw([@drule.match_mp(at)(h)]), @tactics.disch_tac, @tactics.gen_tac, @tactics.disch_tac,
            @class.cond_cases_tac, asm_rw([]),
            meson([int_arith_rule("∀ ofs : Int, ∀ top : Int, ∀ lo : Int, ∀ hi : Int, ∀ x : Int, ofs <= x && x < top → lo <= x && x < hi → !(top <= lo) && !(hi <= ofs)")]),
          ]),
        ])),
      ])),
    ]),
  )
  let _ = lemma(
    "mem_valid_access_drop_1",
    section + "(∀ chunk : Memory_chunk, ∀ b' : Positive, ∀ ofs : Int, ∀ p' : Permission, \{disjoint("ofs + size_chunk(chunk)")} → mem_valid_access(m, chunk, b', ofs, p') → mem_valid_access(m', chunk, b', ofs, p'))",
    seq([gens, @tactics.disch_then(h => @tactics.assume_tac(@drule.match_mp(range_eq)(h))), rw([valid]), meson([])]),
  )
  let _ = lemma(
    "mem_valid_access_drop_2",
    section + "(∀ chunk : Memory_chunk, ∀ b' : Positive, ∀ ofs : Int, ∀ p' : Permission, mem_valid_access(m', chunk, b', ofs, p') → mem_valid_access(m, chunk, b', ofs, p'))",
    seq([gens, @tactics.disch_then(h => @tactics.assume_tac(@drule.match_mp(back)(h))), rw([valid, range]), meson([])]),
  )
  let load_tac = (defs : Array[@kernel.Thm]) => seq([
    gens, @tactics.disch_then(h => seq([
      @tactics.assume_tac(@drule.match_mp(range_eq)(h)), rw([@drule.match_mp(contents)(h)] + defs),
    ])), gens, @tactics.disch_tac, asm_simp([]),
  ])
  let _ = lemma(
    "mem_load_drop",
    section + "(∀ chunk : Memory_chunk, ∀ b' : Positive, ∀ ofs : Int, !(b' == b) || ofs + size_chunk(chunk) <= lo || hi <= ofs || perm_order(p, Readable) → mem_load(chunk, m', b', ofs) == mem_load(chunk, m, b', ofs))",
    load_tac([thm("mem_load"), valid]),
  )
  let _ = lemma(
    "mem_loadbytes_drop",
    section + "(∀ b' : Positive, ∀ ofs : Int, ∀ n : Int, !(b' == b) || ofs + n <= lo || hi <= ofs || perm_order(p, Readable) → mem_loadbytes(m', b', ofs, n) == mem_loadbytes(m, b', ofs, n))",
    load_tac([thm("mem_loadbytes")]),
  )
}

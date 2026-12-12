// CompCert's common/Memory.v (v3.18), section UNCHANGED_ON and
// unchanged_on_implies, lines 4371–4596. The Prop record is a conjunction
// with three projection lemmas. mem_load_as_loadbytes exposes the aligned
// byte read used to derive both typed-load preservation theorems.

///|
fn define_memory_unchanged() -> Unit raise {
  let _ = def(
    "mem_unchanged_on",
    "∀ pred : (Positive, Int) -> Bool, ∀ m : Mem, ∀ m' : Mem, mem_unchanged_on(pred, m, m') == (ple(mem_nextblock(m), mem_nextblock(m')) && (∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, pred(b, ofs) → mem_valid_block(m, b) → mem_perm(m, b, ofs, k, p) == mem_perm(m', b, ofs, k, p)) && (∀ b : Positive, ∀ ofs : Int, pred(b, ofs) → mem_perm(m, b, ofs, Cur, Readable) → zmap_get(ofs, pmap_get(b, mem_contents(m'))) == zmap_get(ofs, pmap_get(b, mem_contents(m)))))",
  )
}

///|
fn prove_memory_unchanged() -> Unit raise {
  let unc = thm("mem_unchanged_on")
  let valid = thm("mem_valid_block")
  let perm_valid = thm("mem_perm_valid_block")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let pred = "∀ pred : (Positive, Int) -> Bool, "
  let pair = pred + "∀ m : Mem, ∀ m' : Mem, "
  let prop = "mem_unchanged_on(pred, m, m')"
  let perm_args = "∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, "
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let project = seq([rw([unc]), meson([])])
  let _ = lemma("mem_unchanged_on_nextblock", pair + prop + " → ple(mem_nextblock(m), mem_nextblock(m'))", project)
  let _ = lemma("mem_unchanged_on_perm", pair + prop + " → (\{perm_args}pred(b, ofs) → mem_valid_block(m, b) → mem_perm(m, b, ofs, k, p) == mem_perm(m', b, ofs, k, p))", project)
  let _ = lemma("mem_unchanged_on_contents", pair + prop + " → (∀ b : Positive, ∀ ofs : Int, pred(b, ofs) → mem_perm(m, b, ofs, Cur, Readable) → zmap_get(ofs, pmap_get(b, mem_contents(m'))) == zmap_get(ofs, pmap_get(b, mem_contents(m))))", project)
  let _ = lemma("mem_unchanged_on_refl", pred + "∀ m : Mem, mem_unchanged_on(pred, m, m)", rw([unc, @lib.thm("Ple_refl")]))
  let vb = lemma(
    "mem_valid_block_unchanged_on",
    pair + "∀ b : Positive, \{prop} → mem_valid_block(m, b) → mem_valid_block(m', b)",
    seq([rw([valid]), meson([thm("mem_unchanged_on_nextblock"), @lib.thm("Plt_Ple_trans")])]),
  )
  let perm1 = lemma(
    "mem_perm_unchanged_on",
    pair + perm_args + "\{prop} → pred(b, ofs) → mem_perm(m, b, ofs, k, p) → mem_perm(m', b, ofs, k, p)",
    meson([thm("mem_unchanged_on_perm"), perm_valid]),
  )
  let _ = lemma(
    "mem_perm_unchanged_on_2",
    pair + perm_args + "\{prop} → pred(b, ofs) → mem_valid_block(m, b) → mem_perm(m', b, ofs, k, p) → mem_perm(m, b, ofs, k, p)",
    meson([thm("mem_unchanged_on_perm")]),
  )
  let _ = lemma(
    "mem_unchanged_on_trans",
    pred + "∀ m1 : Mem, ∀ m2 : Mem, ∀ m3 : Mem, mem_unchanged_on(pred, m1, m2) → mem_unchanged_on(pred, m2, m3) → mem_unchanged_on(pred, m1, m3)",
    seq([
      gens, @tactics.disch_then(h12 => @tactics.disch_then(h23 => seq([
        rw([unc]),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          meson([mp("mem_unchanged_on_nextblock", h12), mp("mem_unchanged_on_nextblock", h23), @lib.thm("Ple_trans")]),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            meson([mp("mem_unchanged_on_perm", h12), mp("mem_unchanged_on_perm", h23), @drule.match_mp(vb)(h12)]),
            meson([mp("mem_unchanged_on_contents", h12), mp("mem_unchanged_on_contents", h23), @drule.match_mp(perm1)(h12)]),
          ])),
        ])),
      ]))),
    ]),
  )
  let _ = lemma(
    "mem_unchanged_on_implies",
    pred + "∀ q : (Positive, Int) -> Bool, ∀ m : Mem, ∀ m' : Mem, \{prop} → (∀ b : Positive, ∀ ofs : Int, q(b, ofs) → mem_valid_block(m, b) → pred(b, ofs)) → mem_unchanged_on(q, m, m')",
    seq([
      gens, @tactics.disch_then(h => seq([
        @tactics.disch_tac, rw([unc, mp("mem_unchanged_on_nextblock", h)]),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          meson([mp("mem_unchanged_on_perm", h)]),
          meson([mp("mem_unchanged_on_contents", h), perm_valid]),
        ])),
      ])),
    ]),
  )
  prove_unchanged_reads()
  prove_unchanged_operations()
}

///|
fn prove_unchanged_reads() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let pair = "∀ pred : (Positive, Int) -> Bool, ∀ m : Mem, ∀ m' : Mem, "
  let prop = "mem_unchanged_on(pred, m, m')"
  let covered = (n : String) => "(∀ i : Int, ofs <= i && i < ofs + \{n} → pred(b, i))"
  let bytes = "∀ b : Positive, ∀ ofs : Int, ∀ n : Int, "
  let typed = "∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, "
  let range = thm("mem_range_perm")
  let range_at = (m : String) => "mem_range_perm(\{m}, b, ofs, ofs + n, Cur, Readable)"
  let loadbytes = thm("mem_loadbytes")
  let zero = "int_of_num(0)"
  let lb1 = lemma(
    "mem_loadbytes_unchanged_on_1",
    pair + bytes + "\{prop} → mem_valid_block(m, b) → \{covered("n")} → mem_loadbytes(m', b, ofs, n) == mem_loadbytes(m, b, ofs, n)",
    seq([
      gens, @tactics.disch_then(h => seq([
        @tactics.disch_tac, @tactics.disch_tac, @class.asm_cases_tac(tm("(n : Int) <= \{zero}")),
        asm_simp([thm("mem_loadbytes_empty")]),
        have("int_of_num(z_to_nat((n : Int))) == n", seq([
          @tactics.match_mp_tac(thm("Z2Nat_id")), meson([int_arith_rule("∀ n : Int, !(n <= \{zero}) → \{zero} <= n")]),
        ])),
        have("\{range_at("m'")} == \{range_at("m")}",
          seq([rw([range]), meson([@drule.match_mp(thm("mem_unchanged_on_perm"))(h)])])),
        asm_rw([loadbytes]), @class.cond_cases_tac, rw([@ind_types.injectivity("option")]),
        @tactics.match_mp_tac(thm("mem_getN_exten")), asm_rw([]),
        meson([@drule.match_mp(thm("mem_unchanged_on_contents"))(h), range]),
      ])),
    ]),
  )
  let _ = lemma(
    "mem_loadbytes_unchanged_on",
    pair + bytes + "∀ bytes : List[Memval], \{prop} → \{covered("n")} → mem_loadbytes(m, b, ofs, n) == SOME(bytes) → mem_loadbytes(m', b, ofs, n) == SOME(bytes)",
    seq([
      gens, @tactics.disch_then(h => seq([
        @tactics.disch_tac, @class.asm_cases_tac(tm("(n : Int) <= \{zero}")),
        asm_simp([thm("mem_loadbytes_empty")]), @tactics.disch_tac,
        have("mem_valid_block(m, b)", meson([
          thm("mem_loadbytes_range_perm"), range, thm("mem_perm_valid_block"),
          int_arith_rule("∀ n : Int, ∀ ofs : Int, !(n <= \{zero}) → ofs <= ofs && ofs < ofs + n"),
        ])),
        asm_simp([@drule.match_mp(lb1)(h)]),
      ])),
    ]),
  )
  let load_as_bytes = lemma(
    "mem_load_as_loadbytes",
    "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, mem_load(chunk, m, b, ofs) == (if divides(align_chunk(chunk), ofs) { option_map(decode_val(chunk), mem_loadbytes(m, b, ofs, size_chunk(chunk))) } else { NONE })",
    seq([
      gens, rw([thm("mem_load"), thm("mem_valid_access"), loadbytes, thm("size_chunk_nat")]),
      @tactics.repeat_tac(@class.cond_cases_tac), asm_rw([@lib.thm("option_map")]), meson([]),
    ]),
  )
  let load1 = lemma(
    "mem_load_unchanged_on_1",
    pair + typed + "\{prop} → mem_valid_block(m, b) → \{covered("size_chunk(chunk)")} → mem_load(chunk, m', b, ofs) == mem_load(chunk, m, b, ofs)",
    seq([
      gens, @tactics.disch_then(h => seq([@tactics.disch_tac, @tactics.disch_tac, asm_simp([load_as_bytes, @drule.match_mp(lb1)(h)])])),
    ]),
  )
  let _ = lemma(
    "mem_load_unchanged_on",
    pair + typed + "∀ v : Val, \{prop} → \{covered("size_chunk(chunk)")} → mem_load(chunk, m, b, ofs) == SOME(v) → mem_load(chunk, m', b, ofs) == SOME(v)",
    seq([
      gens, @tactics.disch_then(h => seq([
        @tactics.disch_tac, @tactics.disch_tac,
        have("mem_valid_block(m, b)", meson([thm("mem_load_valid_access"), thm("mem_valid_access_implies"), thm("perm_order_rules"), thm("mem_valid_access_valid_block")])),
        asm_simp([@drule.match_mp(load1)(h)]),
      ])),
    ]),
  )
}

///|
fn prove_unchanged_operations() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let pred = "∀ pred : (Positive, Int) -> Bool, "
  let unc = thm("mem_unchanged_on")
  let result = "mem_unchanged_on(pred, m, m')"
  let excludes = (lo : String, hi : String) => "(∀ i : Int, \{lo} <= i && i < \{hi} → !pred(b, i))"
  let excluded_range = excludes("lo", "hi")
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let sb = lemma(
    "mem_storebytes_unchanged_on",
    pred + "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ bytes : List[Memval], ∀ m' : Mem, mem_storebytes(m, b, ofs, bytes) == SOME(m') → \{excludes("ofs", "ofs + int_of_num(LENGTH(bytes))")} → \{result}",
    seq([
      gens, @tactics.disch_then(h => seq([
        @tactics.disch_tac,
        rw([unc, mp("mem_nextblock_storebytes", h), @lib.thm("Ple_refl"), mp("mem_storebytes_mem_contents", h)]),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          meson([mp("mem_perm_storebytes_1", h), mp("mem_perm_storebytes_2", h)]),
          seq([
            strip(), @class.asm_cases_tac(tm("(b' : Positive) == b")), asm_simp([@lib.thm("pmap_gss"), @lib.thm("pmap_gso")]),
            @tactics.match_mp_tac(thm("mem_setN_other")), strip(), subst_vars(), meson([]),
          ]),
        ])),
      ])),
    ]),
  )
  let st = lemma(
    "mem_store_unchanged_on",
    pred + "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ v : Val, ∀ m' : Mem, mem_store(chunk, m, b, ofs, v) == SOME(m') → \{excludes("ofs", "ofs + size_chunk(chunk)")} → \{result}",
    seq([
      gens, @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(sb)(mp("mem_store_storebytes", h)))),
      rw([thm("encode_val_length"), @equal.gsym(thm("size_chunk_conv"))]), meson([]),
    ]),
  )
  let _ = lemma(
    "mem_storev_unchanged_on",
    pred + "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Word[64], ∀ v : Val, ∀ m' : Mem, mem_storev(chunk, m, Vptr(b, ofs), v) == SOME(m') → \{excludes("integers_unsigned(ofs)", "integers_unsigned(ofs) + size_chunk(chunk)")} → \{result}",
    seq([gens, @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(st)(mp("mem_storev_store", h)))), meson([])]),
  )
  let _ = lemma(
    "mem_alloc_unchanged_on",
    pred + "∀ m : Mem, ∀ lo : Int, ∀ hi : Int, ∀ m' : Mem, ∀ b : Positive, mem_alloc(m, lo, hi) == (m', b) → \{result}",
    seq([
      gens, @tactics.disch_then(h => seq([
        rw([unc, mp("mem_nextblock_alloc", h), @lib.thm("Ple_succ"), mp("mem_alloc_contents", h)]),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          meson([mp("mem_perm_alloc_1", h), mp("mem_perm_alloc_4", h), mp("mem_fresh_block_alloc", h), thm("mem_valid_not_valid_diff")]),
          seq([
            strip(),
            have("!((b' : Positive) == b)", meson([thm("mem_perm_valid_block"), mp("mem_fresh_block_alloc", h), thm("mem_valid_not_valid_diff")])),
            asm_simp([@lib.thm("pmap_gso")]),
          ]),
        ])),
      ])),
    ]),
  )
  let disjoint = @tactics.prove(
    tm(pred + "∀ b : Positive, ∀ lo : Int, ∀ hi : Int, \{excluded_range} → (∀ b' : Positive, ∀ x : Int, pred(b', x) → !(b' == b) || x < lo || hi <= x)"),
    seq([
      gens, @tactics.disch_tac, gens, @class.asm_cases_tac(tm("(b' : Positive) == b")), asm_rw([]),
      meson([int_arith_rule("∀ x : Int, ∀ lo : Int, ∀ hi : Int, !(lo <= x && x < hi) → x < lo || hi <= x")]),
    ]),
  )
  let free_fields = @drule.match_mp(thm("mem_mkmem_fields"))(@bool.spec_all(thm("mem_unchecked_free_wf")))
  for op in ["free", "drop_perm"] {
    let is_free = op == "free"
    let permission = if is_free { "" } else { "∀ p : Permission, " }
    let args = if is_free { "m, b, lo, hi" } else { "m, b, lo, hi, p" }
    let next = if is_free { "mem_nextblock_free" } else { "mem_nextblock_drop" }
    let forwards = if is_free { "mem_perm_free_1" } else { "mem_perm_drop_3" }
    let backwards = if is_free { "mem_perm_free_3" } else { "mem_perm_drop_4" }
    let _ = lemma(
      "mem_\{op}_unchanged_on",
      pred + "∀ m : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, \{permission}∀ m' : Mem, mem_\{op}(\{args}) == SOME(m') → \{excluded_range} → \{result}",
      seq([
        gens, @tactics.disch_then(h => @tactics.disch_then(excluded => seq([
          have("mem_contents(m') == mem_contents(m)", if is_free {
            rw([mp("mem_free_result", h), thm("mem_unchecked_free"), free_fields])
          } else {
            rw([mp("mem_drop_contents", h)])
          }),
          asm_rw([unc, mp(next, h), @lib.thm("Ple_refl")]),
          meson([mp(forwards, h), mp(backwards, h), @drule.match_mp(disjoint)(excluded)]),
        ]))),
      ]),
    )
  }
}

// CompCert's common/Memory.v (v3.18), store, storev and section STORE.
// mem_write_wf discharges the three record obligations for both store and
// storebytes. Coq's successful dependent pairs are HOL existentials.
// The overlap and pointer-forging corollaries (setN_in through
// load_store_pointer_mismatch) and the signed/unsigned store rewrites
// (store_similar_chunks through store_int16_sign_ext) have no callers in
// the Renumber slice. Its permission and readback results are ported here.

///|
fn written_contents(m : String, bytes : String) -> String {
  "pmap_set(b, mem_setN(\{bytes}, ofs, pmap_get(b, mem_contents(\{m}))), mem_contents(\{m}))"
}

///|
fn define_memory_store() -> Unit raise {
  let contents = written_contents("m", "encode_val(chunk, v)")
  let _ = def(
    "mem_store",
    "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ v : Val, mem_store(chunk, m, b, ofs, v) == (if mem_valid_access(m, chunk, b, ofs, Writable) { SOME(mkmem(\{contents}, mem_access(m), mem_nextblock(m))) } else { NONE })",
  )
  let _ = def(
    "mem_storev",
    "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ addr : Val, ∀ v : Val, mem_storev(chunk, m, addr, v) == (match addr { Vptr(b, ofs) => (if integers_unsigned(ofs) + size_chunk(chunk) <= two_power_nat(64) { mem_store(chunk, m, b, integers_unsigned(ofs), v) } else { NONE }); w => NONE })",
  )
}

///|
/// Both writes change only the contents. Derive the field equations and
/// CompCert's two directions for permission, valid access and valid block.
fn prove_write_fields(op : String, section : String, bytes : String) -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let fields = @drule.match_mp(thm("mem_mkmem_fields"))(@bool.spec_all(thm("mem_write_wf")))
  let project = seq([
    gens, rw([thm("mem_" + op)]), @class.cond_cases_tac,
    asm_rw([@ind_types.distinctness("option"), @ind_types.injectivity("option")]),
    strip(), subst_vars(), rw([fields]),
  ])
  let access = lemma("mem_\{op}_access", section + "mem_access(m2) == mem_access(m1)", project)
  let _ = lemma("mem_\{op}_mem_contents", section + "mem_contents(m2) == \{written_contents("m1", bytes)}", project)
  let next = lemma("mem_nextblock_\{op}", section + "mem_nextblock(m2) == mem_nextblock(m1)", project)
  let project_access = seq([
    gens,
    @tactics.disch_then(h => rw([thm("mem_valid_access"), thm("mem_range_perm"), thm("mem_perm"), @drule.match_mp(access)(h)])),
  ])
  let project_block = seq([gens, @tactics.disch_then(h => rw([thm("mem_valid_block"), @drule.match_mp(next)(h)]))])
  for direction in [("1", "m1", "m2"), ("2", "m2", "m1")] {
    let (suffix, before, after) = direction
    let perm = (m : String) => "mem_perm(\{m}, b', ofs', k, p)"
    let va = (m : String) => "mem_valid_access(\{m}, chunk', b', ofs', p)"
    let vb = (m : String) => "mem_valid_block(\{m}, b')"
    let _ = lemma(
      "mem_perm_\{op}_\{suffix}",
      section + "(∀ b' : Positive, ∀ ofs' : Int, ∀ k : Perm_kind, ∀ p : Permission, \{perm(before)} → \{perm(after)})",
      project_access,
    )
    let _ = lemma(
      "mem_\{op}_valid_access_\{suffix}",
      section + "(∀ chunk' : Memory_chunk, ∀ b' : Positive, ∀ ofs' : Int, ∀ p : Permission, \{va(before)} → \{va(after)})",
      project_access,
    )
    let _ = lemma(
      "mem_\{op}_valid_block_\{suffix}",
      section + "(∀ b' : Positive, \{vb(before)} → \{vb(after)})",
      project_block,
    )
  }
}

///|
fn prove_memory_store() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let store = thm("mem_store")
  let _ = lemma(
    "mem_write_wf",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ bytes : List[Memval], mem_wf(\{written_contents("m", "bytes")}, mem_access(m), mem_nextblock(m))",
    seq([
      rw([thm("mem_wf"), thm("mem_access_max"), thm("mem_nextblock_noaccess")]),
      gens, rw([@lib.thm("pmap_gsspec")]), @class.cond_cases_tac,
      rw([thm("mem_setN_default"), thm("mem_contents_default")]),
    ]),
  )
  let st = "∀ chunk : Memory_chunk, ∀ m1 : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ v : Val, ∀ m2 : Mem, mem_store(chunk, m1, b, ofs, v) == SOME(m2) → "
  let _ = lemma(
    "mem_valid_access_store",
    "∀ m1 : Mem, ∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, ∀ v : Val, mem_valid_access(m1, chunk, b, ofs, Writable) → (∃ m2 : Mem, mem_store(chunk, m1, b, ofs, v) == SOME(m2))",
    seq([strip(), asm_rw([store]), meson([])]),
  )
  prove_write_fields("store", st, "encode_val(chunk, v)")
  let writable = lemma(
    "mem_store_valid_access_3",
    st + "mem_valid_access(m1, chunk, b, ofs, Writable)",
    seq([gens, rw([store]), @class.cond_cases_tac, asm_rw([@ind_types.distinctness("option")])]),
  )
  let _ = lemma(
    "mem_storev_store",
    "∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Word[64], ∀ v : Val, ∀ m : Mem, ∀ m' : Mem, mem_storev(chunk, m, Vptr(b, ofs), v) == SOME(m') → mem_store(chunk, m, b, integers_unsigned(ofs), v) == SOME(m')",
    seq([gens, rw([thm("mem_storev")]), @class.cond_cases_tac, rw([@ind_types.distinctness("option")])]),
  )
  let from_store = seq([
    gens, @tactics.disch_then(h => seq([
      @tactics.assume_tac(@drule.match_mp(thm("mem_store_mem_contents"))(h)),
      @tactics.assume_tac(@drule.match_mp(@drule.match_mp(thm("mem_store_valid_access_1"))(h))(@drule.match_mp(writable)(h))),
    ])),
  ])
  let readable = have(
    "mem_valid_access(m2, chunk, b, ofs, Readable)",
    meson([thm("mem_valid_access_implies"), thm("perm_order_rules")]),
  )
  let same_bytes = lemma(
    "mem_loadbytes_store_same",
    st + "mem_loadbytes(m2, b, ofs, size_chunk(chunk)) == SOME(encode_val(chunk, v))",
    seq([
      from_store, readable,
      @tactics.first_x_assum(h => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("mem_valid_access")]))(h))),
      asm_rw([thm("mem_loadbytes"), @lib.thm("pmap_gss"), @equal.gsym(thm("size_chunk_nat"))]),
      @simp.once_rewrite_tac(ths([@equal.sym(@bool.ispecl(@list.List([tm("(chunk : Memory_chunk)"), tm("(v : Val)")]), thm("encode_val_length")))])),
      rw([thm("mem_getN_setN_same")]),
    ]),
  )
  let similar = lemma(
    "mem_load_store_similar",
    st + "(∀ chunk' : Memory_chunk, size_chunk(chunk') == size_chunk(chunk) → align_chunk(chunk') <= align_chunk(chunk) → (∃ v' : Val, mem_load(chunk', m2, b, ofs) == SOME(v') && decode_encode_val(v, chunk, chunk', v')))",
    seq([
      gens, @tactics.disch_then(h => seq([
        @tactics.assume_tac(@drule.match_mp(same_bytes)(h)),
        @tactics.assume_tac(@drule.match_mp(@drule.match_mp(thm("mem_store_valid_access_1"))(h))(@drule.match_mp(writable)(h))),
      ])),
      readable, strip(),
      have("mem_valid_access(m2, chunk', b, ofs, Readable)", meson([thm("mem_valid_access_compat")])),
      @tactics.first_x_assum(h => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("mem_valid_access")]))(h))),
      @tactics.exists_tac(tm("decode_val(chunk', encode_val(chunk, v))")),
      rw([thm("decode_encode_val_general")]),
      @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(thm("mem_loadbytes_load"))), asm_rw([]),
    ]),
  )
  let similar2 = lemma(
    "mem_load_store_similar_2",
    st + "(∀ chunk' : Memory_chunk, size_chunk(chunk') == size_chunk(chunk) → align_chunk(chunk') <= align_chunk(chunk) → type_of_chunk(chunk') == type_of_chunk(chunk) → mem_load(chunk', m2, b, ofs) == SOME(val_load_result(chunk', v)))",
    seq([gens, @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(similar)(h))), meson([thm("decode_encode_val_similar")])]),
  )
  let _ = lemma(
    "mem_load_store_same",
    st + "mem_load(chunk, m2, b, ofs) == SOME(val_load_result(chunk, v))",
    seq([gens, @tactics.disch_then(h => @tactics.mp_tac(@bool.ispec(tm("(chunk : Memory_chunk)"), @drule.match_mp(similar2)(h)))), rw([@int.thm("INT_LE_REFL")])]),
  )
}

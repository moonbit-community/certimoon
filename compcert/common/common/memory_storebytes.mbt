// CompCert's common/Memory.v (v3.18), storebytes and section STOREBYTES.
// The well-formedness obligations and field proofs are shared with store.
// mem_getN_storebytes_disjoint factors the byte-level part of the two
// disjoint-read proofs. The 32-bit store_int64_split and storev_int64_split
// assume Archi.ptr64 = false. Their private prerequisites setN_concat,
// storebytes_concat and storebytes_split have no other use in the slice.

///|
fn define_memory_storebytes() -> Unit raise {
  let _ = def(
    "mem_storebytes",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ bytes : List[Memval], mem_storebytes(m, b, ofs, bytes) == (if mem_range_perm(m, b, ofs, ofs + int_of_num(LENGTH(bytes)), Cur, Writable) { SOME(mkmem(\{written_contents("m", "bytes")}, mem_access(m), mem_nextblock(m))) } else { NONE })",
  )
}

///|
fn prove_memory_storebytes() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let sb = "∀ m1 : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ bytes : List[Memval], ∀ m2 : Mem, mem_storebytes(m1, b, ofs, bytes) == SOME(m2) → "
  let writable = "mem_range_perm(m1, b, ofs, ofs + int_of_num(LENGTH(bytes)), Cur, Writable)"
  let storebytes = thm("mem_storebytes")
  let distinct = @ind_types.distinctness("option")
  let _ = lemma(
    "mem_range_perm_storebytes",
    "∀ m1 : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ bytes : List[Memval], \{writable} → (∃ m2 : Mem, mem_storebytes(m1, b, ofs, bytes) == SOME(m2))",
    seq([strip(), asm_rw([storebytes]), meson([])]),
  )
  let range = lemma(
    "mem_storebytes_range_perm", sb + writable,
    seq([gens, rw([storebytes]), @class.cond_cases_tac, asm_rw([distinct])]),
  )
  prove_write_fields("storebytes", sb, "bytes")
  let bridge = "∀ m1 : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ chunk : Memory_chunk, ∀ v : Val, ∀ m2 : Mem, "
  let typed = "mem_store(chunk, m1, b, ofs, v) == SOME(m2)"
  let raw = "mem_storebytes(m1, b, ofs, encode_val(chunk, v)) == SOME(m2)"
  let bridge_tac = seq([
    gens, rw([storebytes, thm("mem_store"), thm("mem_valid_access"), thm("encode_val_length"), @equal.gsym(thm("size_chunk_conv"))]),
    @class.asm_cases_tac(tm("mem_range_perm(m1, b, ofs, ofs + size_chunk(chunk), Cur, Writable)")),
    asm_rw([distinct]), @class.cond_cases_tac, asm_rw([distinct]),
  ])
  let _ = lemma("mem_storebytes_store", bridge + raw + " → divides(align_chunk(chunk), ofs) → " + typed, bridge_tac)
  let store_storebytes = lemma("mem_store_storebytes", bridge + typed + " → " + raw, bridge_tac)
  let access = thm("mem_storebytes_access")
  let contents = thm("mem_storebytes_mem_contents")
  let _ = lemma(
    "mem_loadbytes_storebytes_same",
    sb + "mem_loadbytes(m2, b, ofs, int_of_num(LENGTH(bytes))) == SOME(bytes)",
    seq([
      gens, @tactics.disch_then(h => seq([
        @tactics.assume_tac(@drule.match_mp(range)(h)),
        have("mem_range_perm(m1, b, ofs, ofs + int_of_num(LENGTH((bytes : List[Memval]))), Cur, Readable)",
          meson([thm("mem_range_perm_implies"), thm("perm_order_rules")])),
        rw([thm("mem_loadbytes"), @drule.match_mp(contents)(h), @lib.thm("pmap_gss"), thm("Nat2Z_id"), thm("mem_getN_setN_same")]),
        rw([thm("mem_range_perm"), thm("mem_perm"), @drule.match_mp(access)(h)]),
        @tactics.first_x_assum(r => rw([@simp.rewrite_rule(ths([thm("mem_range_perm"), thm("mem_perm")]))(r)])),
      ])),
    ]),
  )
  let disjoint = (n : String) => "!(b' == b) || intv_disjoint((ofs', ofs' + \{n}), (ofs, ofs + int_of_num(LENGTH(bytes))))"
  let outside = (n : String) => "!(b' == b) || ofs' + \{n} <= ofs || ofs + int_of_num(LENGTH(bytes)) <= ofs'"
  let read = (m : String) => "mem_getN(n, ofs', pmap_get(b', mem_contents(\{m})))"
  let getN = lemma(
    "mem_getN_storebytes_disjoint",
    sb + "(∀ b' : Positive, ∀ ofs' : Int, ∀ n : Num, \{disjoint("int_of_num(n)")} → \{read("m2")} == \{read("m1")})",
    seq([
      gens, @tactics.disch_then(h => rw([@drule.match_mp(contents)(h)])), gens,
      @class.asm_cases_tac(tm("(b' : Positive) == b")),
      asm_simp([@lib.thm("pmap_gss"), @lib.thm("pmap_gso"), thm("mem_getN_setN_disjoint")]),
      @tactics.disch_tac, asm_simp([thm("mem_getN_setN_disjoint")]),
    ]),
  )
  let lb = (m : String) => "mem_loadbytes(\{m}, b', ofs', len)"
  let loadbytes = lemma(
    "mem_loadbytes_storebytes_disjoint",
    sb + "(∀ b' : Positive, ∀ ofs' : Int, ∀ len : Int, len >= int_of_num(0) → \{disjoint("len")} → \{lb("m2")} == \{lb("m1")})",
    seq([
      gens, @tactics.disch_then(h => seq([
        gens, rw([int_arith_rule("∀ x : Int, (x >= int_of_num(0)) == (int_of_num(0) <= x)")]),
        @tactics.disch_tac, @tactics.disch_tac,
        have("mem_getN(z_to_nat(len), ofs', pmap_get(b', mem_contents(m2))) == mem_getN(z_to_nat(len), ofs', pmap_get(b', mem_contents(m1)))",
          seq([@tactics.match_mp_tac(@drule.match_mp(getN)(h)), asm_simp([thm("Z2Nat_id")])])),
        asm_rw([thm("mem_loadbytes"), thm("mem_range_perm"), thm("mem_perm"), @drule.match_mp(access)(h)]),
      ])),
    ]),
  )
  let to_disjoint = seq([@tactics.disj2_tac, @tactics.match_mp_tac(@lib.thm("intv_disjoint_range")), asm_rw([@pair.thm("FST"), @pair.thm("SND")])])
  let lb_other = lemma(
    "mem_loadbytes_storebytes_other",
    sb + "(∀ b' : Positive, ∀ ofs' : Int, ∀ len : Int, len >= int_of_num(0) → \{outside("len")} → \{lb("m2")} == \{lb("m1")})",
    seq([
      gens, @tactics.disch_then(h => seq([
        strip(), @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(@drule.match_mp(loadbytes)(h))), asm_rw([]), to_disjoint,
      ])),
    ]),
  )
  let ld = (m : String) => "mem_load(chunk, \{m}, b', ofs')"
  let load_other = lemma(
    "mem_load_storebytes_other",
    sb + "(∀ chunk : Memory_chunk, ∀ b' : Positive, ∀ ofs' : Int, \{outside("size_chunk(chunk)")} → \{ld("m2")} == \{ld("m1")})",
    seq([
      gens, @tactics.disch_then(h => seq([
        gens, @tactics.disch_tac,
        have("mem_getN(size_chunk_nat(chunk), ofs', pmap_get(b', mem_contents(m2))) == mem_getN(size_chunk_nat(chunk), ofs', pmap_get(b', mem_contents(m1)))",
          seq([
            @tactics.match_mp_tac(@drule.match_mp(getN)(h)), rw([@equal.gsym(thm("size_chunk_conv"))]),
            @tactics.first_x_assum(t => @tactics.strip_assume_tac(t)), asm_rw([]), to_disjoint,
          ])),
        asm_rw([thm("mem_load"), thm("mem_valid_access"), thm("mem_range_perm"), thm("mem_perm"), @drule.match_mp(access)(h)]),
      ])),
    ]),
  )
  // The same disjoint-read properties for a typed store.
  let st = "∀ chunk : Memory_chunk, ∀ m1 : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ v : Val, ∀ m2 : Mem, mem_store(chunk, m1, b, ofs, v) == SOME(m2) → "
  let typed_other = (rule : @kernel.Thm) => seq([
    gens, @tactics.disch_then(h => @tactics.mp_tac(@simp.rewrite_rule(ths([
      thm("encode_val_length"), @equal.gsym(thm("size_chunk_conv")),
    ]))(@drule.match_mp(rule)(@drule.match_mp(store_storebytes)(h))))),
  ])
  let _ = lemma(
    "mem_load_store_other",
    st + "(∀ chunk' : Memory_chunk, ∀ b' : Positive, ∀ ofs' : Int, !(b' == b) || ofs' + size_chunk(chunk') <= ofs || ofs + size_chunk(chunk) <= ofs' → mem_load(chunk', m2, b', ofs') == mem_load(chunk', m1, b', ofs'))",
    seq([typed_other(load_other), rw([])]),
  )
  let _ = lemma(
    "mem_loadbytes_store_other",
    st + "(∀ b' : Positive, ∀ ofs' : Int, ∀ n : Int, !(b' == b) || n <= int_of_num(0) || ofs' + n <= ofs || ofs + size_chunk(chunk) <= ofs' → mem_loadbytes(m2, b', ofs', n) == mem_loadbytes(m1, b', ofs', n))",
    seq([
      typed_other(lb_other), @tactics.disch_tac, gens,
      @class.asm_cases_tac(tm("(n : Int) <= int_of_num(0)")), asm_simp([thm("mem_loadbytes_empty")]),
      meson([int_arith_rule("∀ n : Int, !(n <= int_of_num(0)) → n >= int_of_num(0)")]),
    ]),
  )
}

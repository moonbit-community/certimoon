// CompCert's common/Memory.v (v3.18), generic injections across stores
// (lines 2347–2597). The typed-store proofs use the store/storebytes
// equivalence. mem_inj_same_access factors the unchanged permission and
// alignment fields. mem_storebytes_get_other and mem_inj_disjoint_range
// isolate Coq's rewrites for a byte outside the target write.
// mem_storebytes_mapped_inj_result is the record proof once the two
// storebytes results are known. mem_storebytes_get_nil is the pointwise
// identity for the two empty writes of storebytes_empty_inj.

///|
fn prove_memory_inj_store() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let f = "∀ f : \{injection_type}, "
  let rel = "(a : Memval) => (b : Memval) => memval_inject(f, a, b)"
  let zm = "(Memval, Ptree_tree[Memval])"
  let values = (c1 : String, c2 : String) => "memval_inject(f, zmap_get(q, \{c1}), zmap_get(q + delta, \{c2}))"
  let _ = lemma(
    "mem_setN_inj",
    "∀ access : (Int) -> Bool, ∀ delta : Int, " + f + "∀ vl1 : List[Memval], ∀ vl2 : List[Memval], list_forall2(\{rel}, vl1, vl2) → (∀ p : Int, ∀ c1 : \{zm}, ∀ c2 : \{zm}, (∀ q : Int, access(q) → \{values("c1", "c2")}) → (∀ q : Int, access(q) → \{values("mem_setN(vl1, p, c1)", "mem_setN(vl2, p + delta, c2)")}))",
    seq([
      @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.match_mp_tac(thm("list_forall2_induct_at")),
      rw([thm("mem_setN"), int_arith_rule("∀ p : Int, ∀ d : Int, p + d + int_of_num(1) == p + int_of_num(1) + d")]),
      gens, @tactics.strip_tac, gens, @tactics.disch_tac,
      @tactics.first_assum(ih => @tactics.match_mp_tac(ih)),
      gens, @class.asm_cases_tac(tm("(q : Int) == p")),
      asm_simp([@lib.thm("zmap_gsspec"), int_arith_rule("∀ q : Int, ∀ p : Int, ∀ d : Int, (q + d == p + d) == (q == p)")]),
    ]),
  )
  let byte_at = (m : String, b : String, x : String) => "zmap_get(\{x}, pmap_get(\{b}, mem_contents(\{m})))"
  let mapped_bytes = "(∀ src : Positive, ∀ x : Int, ∀ dst : Positive, ∀ shift : Int, f(src) == SOME((dst, shift)) → mem_perm(m1, src, x, Cur, Readable) → memval_inject(f, \{byte_at("n1", "src", "x")}, \{byte_at("n2", "dst", "x + shift")}))"
  let _ = lemma(
    "mem_inj_same_access",
    inj_env + "∀ n1 : Mem, ∀ n2 : Mem, mem_mem_inj(f, m1, m2) → mem_access(n1) == mem_access(m1) → mem_access(n2) == mem_access(m2) → \{mapped_bytes} → mem_mem_inj(f, n1, n2)",
    seq([
      gens, rw([thm("mem_mem_inj"), thm("mem_range_perm"), thm("mem_perm")]),
      @tactics.strip_tac, @tactics.disch_tac, @tactics.disch_tac, asm_rw([]), meson([]),
    ]),
  )
  let _ = lemma(
    "mem_storebytes_get_other",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ bytes : List[Memval], ∀ n : Mem, mem_storebytes(m, b, ofs, bytes) == SOME(n) → (∀ b' : Positive, ∀ x : Int, !(b' == b) || x < ofs || x >= ofs + int_of_num(LENGTH(bytes)) → \{byte_at("n", "b'", "x")} == \{byte_at("m", "b'", "x")})",
    seq([
      gens, @tactics.disch_then(h => rw([@drule.match_mp(thm("mem_storebytes_mem_contents"))(h)])),
      gens, @class.asm_cases_tac(tm("(b' : Positive) == b")),
      asm_simp([@lib.thm("pmap_gss"), @lib.thm("pmap_gso")]),
      @tactics.disch_tac, asm_simp([thm("mem_setN_outside")]),
    ]),
  )
  // A permitted byte mapped from another source block cannot lie inside
  // the target interval. Its preimage would already have Max Nonempty.
  let max_nonempty = @tactics.prove(
    tm("∀ m : Mem, ∀ b : Positive, ∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m, b, x, k, p) → mem_perm(m, b, x, Max, Nonempty)"),
    meson([thm("mem_perm_max"), thm("mem_perm_implies"), @bool.conjunct2(@bool.conjunct2(@bool.conjunct2(thm("perm_order_rules"))))]),
  )
  let preimage = "(x + shift) - delta"
  let _ = lemma(
    "mem_inj_disjoint_range",
    f + "∀ m : Mem, ∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int, ∀ lo : Int, ∀ hi : Int, ∀ k1 : Perm_kind, ∀ p1 : Permission, mem_meminj_no_overlap(f, m) → f(b1) == SOME((b2, delta)) → mem_range_perm(m, b1, lo, hi, k1, p1) → (∀ src : Positive, ∀ x : Int, ∀ shift : Int, ∀ k2 : Perm_kind, ∀ p2 : Permission, !(src == b1) → f(src) == SOME((b2, shift)) → mem_perm(m, src, x, k2, p2) → x + shift < lo + delta || x + shift >= hi + delta)",
    seq([
      gens, rw([thm("mem_meminj_no_overlap"), thm("mem_range_perm")]),
      @tactics.disch_then(no_overlap => seq([
        @tactics.disch_tac, @tactics.disch_tac, gens, @tactics.disch_tac, @tactics.disch_tac, @tactics.disch_tac,
        have("!((lo : Int) <= \{preimage} && \{preimage} < hi)", seq([
          @tactics.disch_tac,
          have("mem_perm(m, b1, \{preimage}, Max, Nonempty)", meson([max_nonempty])),
          have("mem_perm(m, src, x, Max, Nonempty)", meson([max_nonempty])),
          @tactics.mp_tac(@bool.ispecl(@list.List([
            tm("(src : Positive)"), tm("(b2 : Positive)"), tm("(shift : Int)"),
            tm("(b1 : Positive)"), tm("(b2 : Positive)"), tm("(delta : Int)"),
            tm("(x : Int)"), tm("((x : Int) + shift) - delta"),
          ]), no_overlap)),
          asm_rw([int_arith_rule("∀ a : Int, ∀ b : Int, a - b + b == a")]),
        ])),
        @tactics.pop_assum(h => @tactics.mp_tac(h)), int_arith(),
      ])),
    ]),
  )
  prove_mapped_writes()
  prove_other_writes()
}

///|
/// Apply a record projection or operation lemma to its successive premises.
fn inj_match(th : @kernel.Thm, facts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let mut result = th
  for fact in facts {
    result = @drule.match_mp(result)(fact)
  }
  result
}

///|
/// Reduce the injection after a write to its byte contents.
fn inj_of_write(inj : @kernel.Thm, access1 : @kernel.Thm, access2 : @kernel.Thm) -> @tactics.Tactic raise {
  @tactics.match_mp_tac(inj_match(thm("mem_inj_same_access"), [inj, access1, access2]))
}

///|
fn prove_mapped_writes() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let f = "∀ f : \{injection_type}, "
  let rel = "(a : Memval) => (b : Memval) => memval_inject(f, a, b)"
  let args = f + "∀ m1 : Mem, ∀ b1 : Positive, ∀ ofs : Int, ∀ bytes1 : List[Memval], ∀ n1 : Mem, ∀ m2 : Mem, ∀ b2 : Positive, ∀ delta : Int, ∀ bytes2 : List[Memval], "
  let hyps = "mem_mem_inj(f, m1, m2) → mem_storebytes(m1, b1, ofs, bytes1) == SOME(n1) → mem_meminj_no_overlap(f, m1) → f(b1) == SOME((b2, delta)) → list_forall2(\{rel}, bytes1, bytes2) → "
  let target = "mem_storebytes(m2, b2, ofs + delta, bytes2) == SOME(n2)"
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let mapped_result = lemma(
    "mem_storebytes_mapped_inj_result",
    args + "∀ n2 : Mem, " + hyps + "\{target} → mem_mem_inj(f, n1, n2)",
    seq([
      gens, @tactics.disch_then(inj => @tactics.disch_then(st1 => @tactics.disch_then(no_overlap =>
        @tactics.disch_then(map1 => @tactics.disch_then(related => @tactics.disch_then(st2 => {
          let contents = mp("mem_mi_memval", inj)
          let src_contents = mp("mem_storebytes_mem_contents", st1)
          let dst_contents = mp("mem_storebytes_mem_contents", st2)
          let range1 = mp("mem_storebytes_range_perm", st1)
          let outside = @simp.rewrite_rule(ths([
            mp("list_forall2_length", related),
            int_arith_rule("∀ x : Int, ∀ n : Num, ∀ d : Int, x + int_of_num(n) + d == x + d + int_of_num(n)"),
          ]))(
            inj_match(thm("mem_inj_disjoint_range"), [no_overlap, map1, range1]),
          )
          return seq([
            inj_of_write(inj, mp("mem_storebytes_access", st1), mp("mem_storebytes_access", st2)), gens,
            @tactics.disch_then(mapped => @tactics.disch_then(readable => {
              let before = inj_match(contents, [mapped, readable])
              return @tactics.thenl(@class.asm_cases_tac(tm("(src : Positive) == b1")), @list.List([
                seq([
                  // The source block is the written block. Both mappings
                  // therefore use the same destination block and offset.
                  have("(dst : Positive) == b2 && (shift : Int) == delta", seq([
                    @tactics.mp_tac(mapped), asm_rw([map1, @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]),
                  ])),
                  @tactics.pop_assum(eq => @tactics.strip_assume_tac(eq)),
                  @tactics.mp_tac(readable),
                  @tactics.mp_tac({
                    let set = @bool.ispecl(@list.List([
                      tm("(q : Int) => mem_perm(m1, b1, q, Cur, Readable)"), tm("(delta : Int)"),
                    ]), thm("mem_setN_inj"))
                    let writes = @bool.ispecl(@list.List([
                      tm("(ofs : Int)"), tm("pmap_get(b1, mem_contents(m1))"), tm("pmap_get(b2, mem_contents(m2))"),
                    ]), @drule.match_mp(set)(related))
                    let preserves = @drule.match_mp(@simp.rewrite_rule(ths([]))(writes))(@drule.match_mp(contents)(map1))
                    @bool.ispec(tm("(x : Int)"), preserves)
                  }),
                  asm_simp([src_contents, dst_contents, @lib.thm("pmap_gss")]), meson([]),
                ]),
                seq([
                  // A different source cannot reach the target bytes being
                  // overwritten, even when it maps to the same target block.
                  have("!((dst : Positive) == b2) || x + shift < ofs + delta || x + shift >= ofs + delta + int_of_num(LENGTH((bytes2 : List[Memval])))", seq([
                    @class.asm_cases_tac(tm("(dst : Positive) == b2")), asm_rw([]),
                    @tactics.mp_tac(mapped), @tactics.mp_tac(readable), asm_rw([]), meson([outside]),
                  ])),
                  asm_simp([mp("mem_storebytes_get_other", st1), mp("mem_storebytes_get_other", st2), before]),
                ]),
              ]))
            })),
          ])
        })))))),
    ]),
  )
  let mapped = lemma(
    "mem_storebytes_mapped_inj",
    args + hyps + "(∃ n2 : Mem, \{target} && mem_mem_inj(f, n1, n2))",
    seq([
      gens, @tactics.disch_then(inj => @tactics.disch_then(st1 => @tactics.disch_then(no_overlap =>
        @tactics.disch_then(map1 => @tactics.disch_then(related => {
          let to_target = inj_match(thm("mem_range_perm_inj"), [inj, mp("mem_storebytes_range_perm", st1), map1])
          let target_range = @simp.rewrite_rule(ths([
            mp("list_forall2_length", related), int_arith_rule("∀ x : Int, ∀ n : Num, ∀ d : Int, (x + int_of_num(n)) + d == (x + d) + int_of_num(n)"),
          ]))(to_target)
          let result = inj_match(mapped_result, [inj, st1, no_overlap, map1, related])
          return seq([@tactics.mp_tac(mp("mem_range_perm_storebytes", target_range)), meson([result])])
        }))))),
    ]),
  )
  let _ = lemma(
    "mem_store_mapped_inj",
    f + "∀ chunk : Memory_chunk, ∀ m1 : Mem, ∀ b1 : Positive, ∀ ofs : Int, ∀ v1 : Val, ∀ n1 : Mem, ∀ m2 : Mem, ∀ b2 : Positive, ∀ delta : Int, ∀ v2 : Val, mem_mem_inj(f, m1, m2) → mem_store(chunk, m1, b1, ofs, v1) == SOME(n1) → mem_meminj_no_overlap(f, m1) → f(b1) == SOME((b2, delta)) → val_inject(f, v1, v2) → (∃ n2 : Mem, mem_store(chunk, m2, b2, ofs + delta, v2) == SOME(n2) && mem_mem_inj(f, n1, n2))",
    seq([
      gens, @tactics.disch_then(inj => @tactics.disch_then(st1 => @tactics.disch_then(no_overlap =>
        @tactics.disch_then(map1 => @tactics.disch_then(related => {
          let va = inj_match(thm("mem_valid_access_inj"), [inj, map1, mp("mem_store_valid_access_3", st1)])
          let align = @bool.conjunct2(@simp.rewrite_rule(ths([thm("mem_valid_access")]))(va))
          let encoded = @bool.ispec(tm("(chunk : Memory_chunk)"), mp("encode_val_inject", related))
          let result = inj_match(mapped, [inj, mp("mem_store_storebytes", st1), no_overlap, map1, encoded])
          return seq([@tactics.strip_assume_tac(result), meson([align, thm("mem_storebytes_store")])])
        }))))),
    ]),
  )
}

///|
fn prove_other_writes() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let f = "∀ f : \{injection_type}, "
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let distinct = @ind_types.distinctness("option")
  let unchanged = (m : String) => @kernel.refl(tm("mem_access((\{m} : Mem))"))
  let unmapped = lemma(
    "mem_storebytes_unmapped_inj",
    f + "∀ m1 : Mem, ∀ b1 : Positive, ∀ ofs : Int, ∀ bytes1 : List[Memval], ∀ n1 : Mem, ∀ m2 : Mem, mem_mem_inj(f, m1, m2) → mem_storebytes(m1, b1, ofs, bytes1) == SOME(n1) → f(b1) == NONE → mem_mem_inj(f, n1, m2)",
    seq([
      gens, @tactics.disch_then(inj => @tactics.disch_then(st => @tactics.disch_then(none => seq([
        inj_of_write(inj, mp("mem_storebytes_access", st), unchanged("m2")), gens,
        @tactics.disch_then(mapped => @tactics.disch_then(readable => seq([
          have("!((src : Positive) == b1)", seq([@tactics.disch_tac, @tactics.mp_tac(mapped), asm_rw([none, distinct])])),
          asm_simp([mp("mem_storebytes_get_other", st), inj_match(thm("mem_mi_memval"), [inj, mapped, readable])]),
        ]))),
      ])))),
    ]),
  )
  let _ = lemma(
    "mem_store_unmapped_inj",
    f + "∀ chunk : Memory_chunk, ∀ m1 : Mem, ∀ b1 : Positive, ∀ ofs : Int, ∀ v1 : Val, ∀ n1 : Mem, ∀ m2 : Mem, mem_mem_inj(f, m1, m2) → mem_store(chunk, m1, b1, ofs, v1) == SOME(n1) → f(b1) == NONE → mem_mem_inj(f, n1, m2)",
    seq([gens, @tactics.disch_then(inj => @tactics.disch_then(st => @tactics.accept_tac(@drule.match_mp(@drule.match_mp(unmapped)(inj))(mp("mem_store_storebytes", st)))))]),
  )
  let excludes = (n : String) => "(∀ b' : Positive, ∀ delta : Int, ∀ ofs' : Int, f(b') == SOME((b, delta)) → mem_perm(m1, b', ofs', Cur, Readable) → !(ofs <= ofs' + delta && ofs' + delta < ofs + \{n}))"
  let outside = lemma(
    "mem_storebytes_outside_inj",
    f + "∀ m1 : Mem, ∀ m2 : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ bytes2 : List[Memval], ∀ m2' : Mem, mem_mem_inj(f, m1, m2) → \{excludes("int_of_num(LENGTH(bytes2))")} → mem_storebytes(m2, b, ofs, bytes2) == SOME(m2') → mem_mem_inj(f, m1, m2')",
    seq([
      gens, @tactics.disch_then(inj => @tactics.disch_then(excluded => @tactics.disch_then(st => seq([
        inj_of_write(inj, unchanged("m1"), mp("mem_storebytes_access", st)), gens,
        @tactics.disch_then(mapped => @tactics.disch_then(readable => seq([
          have("!((dst : Positive) == b) || x + shift < ofs || x + shift >= ofs + int_of_num(LENGTH((bytes2 : List[Memval])))", seq([
            @class.asm_cases_tac(tm("(dst : Positive) == b")), asm_rw([]),
            @tactics.mp_tac(mapped), @tactics.mp_tac(readable), asm_rw([]),
            meson([excluded, int_arith_rule("∀ x : Int, ∀ l : Int, ∀ h : Int, !(l <= x && x < h) → x < l || x >= h")]),
          ])),
          asm_simp([mp("mem_storebytes_get_other", st), inj_match(thm("mem_mi_memval"), [inj, mapped, readable])]),
        ]))),
      ])))),
    ]),
  )
  let _ = lemma(
    "mem_store_outside_inj",
    f + "∀ m1 : Mem, ∀ m2 : Mem, ∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, ∀ v : Val, ∀ m2' : Mem, mem_mem_inj(f, m1, m2) → \{excludes("size_chunk(chunk)")} → mem_store(chunk, m2, b, ofs, v) == SOME(m2') → mem_mem_inj(f, m1, m2')",
    seq([
      gens, @tactics.disch_then(inj => @tactics.disch_then(excluded => @tactics.disch_then(st => {
        let raw = @bool.ispecl(@list.List([tm("(b : Positive)"), tm("(ofs : Int)"), tm("encode_val(chunk, v)"), tm("(m2' : Mem)")]), @drule.match_mp(outside)(inj))
        let compatible = @simp.rewrite_rule(ths([thm("encode_val_length"), @equal.gsym(thm("size_chunk_conv"))]))(raw)
        @tactics.accept_tac(@drule.match_mp(@drule.match_mp(compatible)(excluded))(mp("mem_store_storebytes", st)))
      }))),
    ]),
  )
  let empty = lemma(
    "mem_storebytes_get_nil",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ n : Mem, mem_storebytes(m, b, ofs, NIL) == SOME(n) → (∀ b' : Positive, ∀ x : Int, zmap_get(x, pmap_get(b', mem_contents(n))) == zmap_get(x, pmap_get(b', mem_contents(m))))",
    seq([
      gens, @tactics.disch_then(st => seq([
        gens, @tactics.match_mp_tac(mp("mem_storebytes_get_other", st)), rw([@lists.thm("LENGTH")]),
        @tactics.disj2_tac, int_arith(),
      ])),
    ]),
  )
  let _ = lemma(
    "mem_storebytes_empty_inj",
    f + "∀ m1 : Mem, ∀ b1 : Positive, ∀ ofs1 : Int, ∀ m1' : Mem, ∀ m2 : Mem, ∀ b2 : Positive, ∀ ofs2 : Int, ∀ m2' : Mem, mem_mem_inj(f, m1, m2) → mem_storebytes(m1, b1, ofs1, NIL) == SOME(m1') → mem_storebytes(m2, b2, ofs2, NIL) == SOME(m2') → mem_mem_inj(f, m1', m2')",
    seq([
      gens, @tactics.disch_then(inj => @tactics.disch_then(st1 => @tactics.disch_then(st2 => seq([
        inj_of_write(inj, mp("mem_storebytes_access", st1), mp("mem_storebytes_access", st2)),
        rw([@drule.match_mp(empty)(st1), @drule.match_mp(empty)(st2)]),
        @tactics.accept_tac(mp("mem_mi_memval", inj)),
      ])))),
    ]),
  )
}

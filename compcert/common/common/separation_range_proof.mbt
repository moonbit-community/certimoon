// CompCert v3.18, common/Separation.v. See separation.mbt for the license.

///|
fn prove_sep_range() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let sep = thm("sepconj_pred")
  let dist = thm("disjoint_footprint")
  let union = thm("sepconj_footprint")
  let pred = thm("sep_range_pred")
  let foot = thm("sep_range_footprint")
  let _ = lemma("alloc_rule", (
    #|∀ m : Mem, ∀ lo : Int, ∀ hi : Int, ∀ b : Positive, ∀ m' : Mem, ∀ p : Massert,
    #|mem_alloc(m, lo, hi) == (m', b) → int_of_num(0) <= lo → hi <= two_power_nat(64) →
    #|m_pred(p, m) → m_pred(sepconj(sep_range(b, lo, hi), p), m')
  ), seq([
    gens, @tactics.disch_then(alloc => {
      let fact = (name : String) => @drule.match_mp(thm(name))(alloc)
      let changed = @bool.spec(tm("m_footprint((p : Massert))"), fact("mem_alloc_unchanged_on"))
      seq([
        @tactics.disch_tac, @tactics.disch_tac, @tactics.disch_then(frame => {
          let kept = @drule.match_mp(@drule.match_mp(thm("m_invar"))(frame))(changed)
          seq([
            asm_rw([sep, pred, kept, dist, foot]),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              meson([fact("mem_perm_alloc_2"), thm("mem_perm_implies"), thm("perm_order_rules")]),
              meson([frame, fact("mem_fresh_block_alloc"), thm("m_valid")]),
            ])),
          ])
        }),
      ])
    }),
  ]))

  // Allow a gap between the two ranges. The right endpoint of the
  // first range need not be above lo in the aligned variant.
  let block = "∀ b : Positive, ∀ lo : Int, ∀ hi : Int, "
  let gap = @tactics.prove(tm(block + (
    #|∀ left : Int, ∀ right : Int, lo <= right && right <= hi → left <= right →
    #|massert_imp(sep_range(b, lo, hi), sepconj(sep_range(b, lo, left), sep_range(b, right, hi)))
  )), seq([
    rw([thm("massert_imp"), sep, pred, dist, union, foot]), strip(), subst_vars(),
    @tactics.try_tac(@tactics.first_assum(h => @tactics.match_mp_tac(h))),
    asm_int_arith(),
  ]))
  let frame = @tactics.prove(tm((
    #|∀ p : Massert, ∀ q : Massert, ∀ r : Massert, ∀ s : Massert, ∀ m : Mem,
    #|massert_imp(p, sepconj(q, r)) → m_pred(sepconj(p, s), m) →
    #|m_pred(sepconj(q, sepconj(r, s)), m)
  )), seq([rw([thm("massert_imp"), sep, dist, union]), meson([])]))
  let args = block + "∀ p : Massert, ∀ mid : Int, "
  let original = "m_pred(sepconj(sep_range(b, lo, hi), p), m) → "
  let split = (right : String) => {
    let rule = @bool.specl(@list.List([
      tm("(b : Positive)"), tm("(lo : Int)"), tm("(hi : Int)"), tm("(mid : Int)"), tm(right),
    ]), gap)
    seq([@tactics.mp_tac(rule), asm_rw([@int.thm("INT_LE_REFL")]), meson([frame])])
  }
  let normal = args + "∀ m : Mem, lo <= mid && mid <= hi → " + original
  let partition = lemma("range_split", normal +
    "m_pred(sepconj(sep_range(b, lo, mid), sepconj(sep_range(b, mid, hi), p)), m)",
    seq([gens, @tactics.disch_then(@tactics.strip_assume_tac), split("(mid : Int)")]))
  for (side, remaining) in [("left", "mid, hi"), ("right", "lo, mid")] {
    let _ = lemma("range_drop_" + side, normal +
      "m_pred(sepconj(sep_range(b, \{remaining}), p), m)", seq([
        gens, @tactics.disch_then(bounds => @tactics.disch_then(src =>
          @tactics.mp_tac(@drule.match_mp(@drule.match_mp(partition)(bounds))(src)))),
        rw([sep, dist, union]), meson([]),
      ]))
  }
  let _ = lemma("range_split_2", args + (
    #|∀ al : Int, ∀ m : Mem, lo <= align(mid, al) && align(mid, al) <= hi → al > int_of_num(0) →
  ) + original + "m_pred(sepconj(sep_range(b, lo, mid), sepconj(sep_range(b, align(mid, al), hi), p)), m)",
    seq([
      gens, @tactics.disch_then(@tactics.strip_assume_tac),
      @tactics.disch_then(pos => @tactics.assume_tac(@drule.match_mp(thm("align_le"))(pos))),
      split("align((mid : Int), (al : Int))"),
    ]))
  let _ = lemma("range_preserved", "∀ m : Mem, ∀ m' : Mem, " + block + (
    #|m_pred(sep_range(b, lo, hi), m) →
    #|(∀ i : Int, ∀ k : Perm_kind, ∀ p : Permission,
    #|  lo <= i && i < hi → mem_perm(m, b, i, k, p) → mem_perm(m', b, i, k, p)) →
    #|m_pred(sep_range(b, lo, hi), m')
  ), seq([rw([pred]), meson([])]))
}

///|
fn prove_sep_contains() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let pred = thm("sep_contains_pred")
  let foot = thm("sep_contains_footprint")
  let sep = thm("sepconj_pred")
  let dist = thm("disjoint_footprint")
  let args = "∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, "
  let reads = "∀ spec : (Val) -> Bool, ∀ m : Mem, " + args + "m_pred(sep_contains(chunk, b, ofs, spec), m) → "
  let no_overflow = lemma("contains_no_overflow", reads + "int_of_num(0) <= ofs && ofs <= \{ptr_max}", seq([
    gens, rw([pred]), @tactics.mp_tac(@bool.spec(tm("(chunk : Memory_chunk)"), thm("size_chunk_pos"))),
    strip(), asm_int_arith(),
  ]))
  let load = lemma("load_rule", reads + "(∃ v : Val, mem_load(chunk, m, b, ofs) == SOME(v) && spec(v))",
    seq([rw([pred]), meson([])]))

  // The byte bound in sep_contains discharges both the pointer round
  // trip and the extra RV64 end-of-access check in mem_loadv/mem_storev.
  let repr = @tactics.prove(tm((
    $|∀ x : Int, int_of_num(0) <= x && x <= \{ptr_max} →
    #|  integers_unsigned((integers_repr(x) : Word[64])) == x
  )), seq([
    strip(), @tactics.match_mp_tac(thm("integers_unsigned_repr")), asm_rw([@words.thm("DIMINDEX_64")]),
  ]))
  let facts = (p : @kernel.Thm) => @bool.conjuncts_rule(@simp.rewrite_rule(ths([pred]))(p)).to_array()
  let at_ptr = (op : String, p : @kernel.Thm) => {
    let exact = @drule.match_mp(repr)(@drule.match_mp(no_overflow)(p))
    rw([thm(op), exact, facts(p)[1]])
  }
  let ptr = "Vptr(b, integers_repr(ofs))"
  let _ = lemma("loadv_rule", reads + "(∃ v : Val, mem_loadv(chunk, m, \{ptr}) == SOME(v) && spec(v))",
    seq([gens, @tactics.disch_then(h => seq([
      at_ptr("mem_loadv", h), @tactics.accept_tac(@drule.match_mp(load)(h)),
    ]))]))

  let stores = (
    #|∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ v : Val, ∀ spec1 : (Val) -> Bool,
  )
  let frame = "∀ p : Massert, m_pred(sepconj(sep_contains(chunk, b, ofs, spec1), p), m) → "
  let update = stores + "∀ spec : (Val) -> Bool, " + frame + "spec(val_load_result(chunk, v)) → "
  let result = (op : String) => "(∃ m' : Mem, \{op} == SOME(m') && "
  let post = "m_pred(sepconj(sep_contains(chunk, b, ofs, spec), p), m'))"
  let direct = result("mem_store(chunk, m, b, ofs, v)")
  let through = result("mem_storev(chunk, m, \{ptr}, v)")
  let split = (h : @kernel.Thm) => @bool.conjuncts_rule(@simp.rewrite_rule(ths([sep]))(h)).to_array()
  let weaken = @tactics.prove(tm("∀ m : Mem, " + args + (
    #|mem_valid_access(m, chunk, b, ofs, Freeable) → mem_valid_access(m, chunk, b, ofs, Writable)
  )), meson([thm("mem_valid_access_implies"), thm("perm_order_rules")]))
  let store = lemma("store_rule", update + direct + post, seq([
    gens, @tactics.disch_then(h => @tactics.disch_then(spec => {
      let state = split(h)
      let cell = facts(state[0])
      let writable = @drule.match_mp(weaken)(cell[2])
      let success = @bool.spec(tm("(v : Val)"), @drule.match_mp(thm("mem_valid_access_store"))(writable))
      @tactics.choose_then(write => {
        let mp = (name : String) => @drule.match_mp(thm(name))(write)
        let valid = @drule.match_mp(mp("mem_store_valid_access_1"))(cell[2])
        let stable = @bool.spec(tm("m_footprint((p : Massert))"), mp("mem_store_unchanged_on"))
        let disjoint = @simp.rewrite_rule(ths([dist, foot]))(state[2])
        let target = @kernel.rand(@kernel.rand(@kernel.concl(write)))
        seq([
          @tactics.exists_tac(target),
          rw([write, sep, pred, cell[0], cell[1], valid, dist, foot, disjoint]),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([@tactics.exists_tac(tm("val_load_result((chunk : Memory_chunk), (v : Val))")),
              rw([mp("mem_load_store_same"), spec])]),
            seq([@tactics.match_mp_tac(@drule.match_mp(thm("m_invar"))(state[1])),
              @tactics.match_mp_tac(stable), meson([disjoint])]),
          ])),
        ])
      })(success)
    })),
  ]))
  let storev = lemma("storev_rule", update + through + post, seq([
    gens, @tactics.disch_then(h => seq([
      at_ptr("mem_storev", split(h)[0]), @tactics.match_accept_tac(@drule.match_mp(store)(h)),
    ])),
  ]))
  let _ = lemma("range_contains", args + (
    #|∀ p : Massert, ∀ m : Mem,
    #|m_pred(sepconj(sep_range(b, ofs, ofs + size_chunk(chunk)), p), m) →
    #|int_divides(align_chunk(chunk), ofs) →
    #|m_pred(sepconj(sep_contains(chunk, b, ofs, (v : Val) => T), p), m)
  ), seq([
    gens, rw([sep, pred, thm("sep_range_pred"), dist, foot, thm("sep_range_footprint")]),
    @tactics.disch_then(@tactics.strip_assume_tac), @tactics.disch_tac, asm_rw([]),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      @tactics.all_tac, @tactics.match_mp_tac(thm("mem_valid_access_load")),
    ])), rw([thm("mem_valid_access"), thm("mem_range_perm")]), meson([]),
  ]))
  let _ = lemma("contains_imp", "∀ spec1 : (Val) -> Bool, ∀ spec2 : (Val) -> Bool, " + args + (
    #|(∀ v : Val, spec1(v) → spec2(v)) →
    #|massert_imp(sep_contains(chunk, b, ofs, spec1), sep_contains(chunk, b, ofs, spec2))
  ), seq([rw([thm("massert_imp"), pred, foot]), strip(), meson([])]))

  // Exact-value postconditions specialize the predicate to equality.
  let exact = "m_pred(sepconj(sep_hasvalue(chunk, b, ofs, val_load_result(chunk, v)), p), m'))"
  for (name, op, rule) in [("store_rule'", direct, store), ("storev_rule'", through, storev)] {
    let spec = @bool.specl(@list.List([
      "(chunk : Memory_chunk)", "(m : Mem)", "(b : Positive)", "(ofs : Int)", "(v : Val)",
      "(spec1 : (Val) -> Bool)", "(x : Val) => x == val_load_result((chunk : Memory_chunk), (v : Val))",
      "(p : Massert)",
    ].map(tm)), rule)
    let _ = lemma(name, stores + frame + op + exact, seq([
      gens, @tactics.mp_tac(spec), rw([thm("sep_hasvalue")]),
    ]))
  }
}

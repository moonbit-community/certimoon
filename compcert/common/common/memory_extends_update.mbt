// CompCert's common/Memory.v (v3.18): stores, allocation and free
// under memory extension. The outside-store variants await a caller.
// mem_extends_write_fields shares the permission and nextblock argument
// between the two kinds of write.

///|
fn prove_memory_extends_updates() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ext = thm("mem_extends")
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let no_overlap = @tactics.prove(
    tm("∀ m : Mem, mem_meminj_no_overlap(inject_id, m)"),
    seq([rw([thm("mem_meminj_no_overlap"), thm("inject_id"), @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]), strip(), subst_vars(), asm_rw([])]),
  )
  let write_fields = lemma(
    "mem_extends_write_fields",
    "∀ m1 : Mem, ∀ m2 : Mem, ∀ n1 : Mem, ∀ n2 : Mem, mem_extends(m1, m2) → mem_mem_inj(inject_id, n1, n2) → mem_nextblock(n1) == mem_nextblock(m1) → mem_nextblock(n2) == mem_nextblock(m2) → mem_access(n1) == mem_access(m1) → mem_access(n2) == mem_access(m2) → mem_extends(n1, n2)",
    seq([gens, @tactics.disch_then(h => seq([
      @tactics.assume_tac(mp("mem_mext_next", h)),
      @tactics.assume_tac(@simp.rewrite_rule(ths([thm("mem_perm")]))(mp("mem_mext_perm_inv", h))),
    ])), @tactics.repeat_tac(@tactics.disch_tac), asm_rw([ext, thm("mem_perm")])]),
  )
  let bytes_id = @tactics.prove(
    tm("memval_lessdef == ((x : Memval) => (y : Memval) => memval_inject(inject_id, x, y))"),
    rw([@class.thm("FUN_EQ_THM"), thm("memval_lessdef")]),
  )
  let within = (op : String) => seq([
    gens, @tactics.disch_then(h => @tactics.disch_then(source => @tactics.disch_then(related => {
      let values = if op == "store" {
        @simp.rewrite_rule(ths([@equal.gsym(thm("val_inject_id"))]))(related)
      } else {
        @simp.rewrite_rule(ths([bytes_id]))(related)
      }
      let result = inj_match(thm("mem_" + op + "_mapped_inj"), [
        mp("mem_mext_inj", h), source, @bool.ispec(tm("(m1 : Mem)"), no_overlap),
        @bool.ispec(tm("(b : Positive)"), thm("inject_id")), values,
      ])
      @tactics.choose_then(w => {
        let target = @bool.conjunct1(w)
        let extends_after = inj_match(write_fields, [h, @bool.conjunct2(w),
          mp("mem_nextblock_" + op, source), mp("mem_nextblock_" + op, target),
          mp("mem_" + op + "_access", source), mp("mem_" + op + "_access", target)])
        seq([@tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.concl(target)))),
          @tactics.accept_tac(@bool.conj(target, extends_after))])
      })(@simp.rewrite_rule(ths([@int.thm("INT_ADD_RID")]))(result))
    }))),
  ])
  let store = lemma(
    "mem_store_within_extends",
    "∀ chunk : Memory_chunk, ∀ m1 : Mem, ∀ m2 : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ v1 : Val, ∀ m1' : Mem, ∀ v2 : Val, mem_extends(m1, m2) → mem_store(chunk, m1, b, ofs, v1) == SOME(m1') → val_lessdef(v1, v2) → (∃ m2' : Mem, mem_store(chunk, m2, b, ofs, v2) == SOME(m2') && mem_extends(m1', m2'))",
    within("store"),
  )
  let _ = lemma(
    "mem_storebytes_within_extends",
    "∀ m1 : Mem, ∀ m2 : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ bytes1 : List[Memval], ∀ m1' : Mem, ∀ bytes2 : List[Memval], mem_extends(m1, m2) → mem_storebytes(m1, b, ofs, bytes1) == SOME(m1') → list_forall2(memval_lessdef, bytes1, bytes2) → (∃ m2' : Mem, mem_storebytes(m2, b, ofs, bytes2) == SOME(m2') && mem_extends(m1', m2'))",
    within("storebytes"),
  )
  let _ = lemma(
    "mem_storev_extends",
    "∀ chunk : Memory_chunk, ∀ m1 : Mem, ∀ m2 : Mem, ∀ addr1 : Val, ∀ v1 : Val, ∀ m1' : Mem, ∀ addr2 : Val, ∀ v2 : Val, mem_extends(m1, m2) → mem_storev(chunk, m1, addr1, v1) == SOME(m1') → val_lessdef(addr1, addr2) → val_lessdef(v1, v2) → (∃ m2' : Mem, mem_storev(chunk, m2, addr2, v2) == SOME(m2') && mem_extends(m1', m2'))",
    seq([
      gens, @tactics.disch_tac, @tactics.struct_cases_tac(@bool.ispec(tm("(addr1 : Val)"), @ind_types.cases("val"))),
      rw([thm("mem_storev"), thm("val_lessdef_iff"), @ind_types.distinctness("option"), @equal.gsym(@ind_types.distinctness("val"))]),
      @class.cond_cases_tac, rw([@ind_types.distinctness("option")]),
      @tactics.disch_tac, @tactics.disch_then(h => @tactics.subst1_tac(@equal.sym(h))),
      asm_rw([]), meson([@simp.rewrite_rule(ths([thm("val_lessdef_iff")]))(store)]),
    ]),
  )
  let mm = "∀ m1 : Mem, ∀ m2 : Mem, "
  let _ = lemma(
    "mem_free_parallel_extends",
    mm + "∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ m1' : Mem, mem_extends(m1, m2) → mem_free(m1, b, lo, hi) == SOME(m1') → (∃ m2' : Mem, mem_free(m2, b, lo, hi) == SOME(m2') && mem_extends(m1', m2'))",
    seq([
      gens, @tactics.disch_then(h => @tactics.disch_then(f1 => seq([
        @tactics.assume_tac(h), @tactics.assume_tac(mp("mem_free_range_perm", f1)),
        have("mem_range_perm(m2, b, lo, hi, Cur, Freeable)", meson([thm("mem_range_perm"), thm("mem_perm_extends")])),
        @tactics.pop_assum(r => @tactics.choose_then(f2 => {
          let target = @kernel.rand(@kernel.rand(@kernel.concl(f2)))
          let left = inj_match(thm("mem_free_left_inj"), [mp("mem_mext_inj", h), f1])
          let right = inj_match(thm("mem_free_right_inj"), [left, f2])
          let outside = @simp.rewrite_rule(ths([thm("inject_id"), @ind_types.injectivity("option"), @pair.thm("PAIR_EQ"), @int.thm("INT_ADD_RID")]))(right)
          return seq([
            @tactics.exists_tac(target), rw([f2, ext, mp("mem_nextblock_free", f1), mp("mem_nextblock_free", f2), mp("mem_mext_next", h)]),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([@tactics.match_mp_tac(outside), gens, @tactics.strip_tac, subst_vars(), rw([@int.thm("INT_ADD_RID")]), meson([mp("mem_perm_free_2", f1)])]),
              seq([rw([mp("mem_free_perm", f1), mp("mem_free_perm", f2)]), meson([mp("mem_mext_perm_inv", h)])]),
            ])),
          ])
        })(mp("mem_range_perm_free", r))),
      ]))),
    ]),
  )
  let _ = lemma(
    "mem_alloc_extends",
    mm + "∀ lo1 : Int, ∀ hi1 : Int, ∀ b : Positive, ∀ m1' : Mem, ∀ lo2 : Int, ∀ hi2 : Int, mem_extends(m1, m2) → mem_alloc(m1, lo1, hi1) == (m1', b) → lo2 <= lo1 → hi1 <= hi2 → (∃ m2' : Mem, mem_alloc(m2, lo2, hi2) == (m2', b) && mem_extends(m1', m2'))",
    seq([
      gens, @tactics.disch_then(h => @tactics.disch_then(a1 => seq([
        @tactics.disch_tac, @tactics.disch_tac,
        @tactics.assume_tac(mp("mem_mext_next", h)), @tactics.assume_tac(mp("mem_alloc_result", a1)),
        have("mem_alloc(m2, lo2, hi2) == (FST(mem_alloc(m2, lo2, hi2)), b)",
          asm_rw([thm("mem_alloc"), @pair.thm("FST"), @pair.thm("PAIR_EQ")])),
        @tactics.pop_assum(a2 => {
          let inj2 = inj_match(thm("mem_alloc_right_inj"), [mp("mem_mext_inj", h), a2])
          let mapped = @bool.ispecl(@list.List([tm("(b : Positive)"), tm("int_of_num(0)")]), inj_match(thm("mem_alloc_left_mapped_inj"), [inj2, a1]))
          return seq([
            @tactics.exists_tac(tm("FST(mem_alloc(m2, lo2, hi2))")),
            @tactics.thenl(@tactics.conj_tac, @list.List([@tactics.accept_tac(a2), @tactics.all_tac])),
            rw([ext, mp("mem_nextblock_alloc", a1), mp("mem_nextblock_alloc", a2), mp("mem_mext_next", h)]),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([
                @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(mapped)),
                rw([thm("mem_inj_offset_aligned"), @int.integer_rule(tm("∀ n : Int, divides(n, int_of_num(0))")), thm("inject_id"), @int.thm("INT_ADD_RID")]),
                meson([mp("mem_valid_new_block", a2), mp("mem_perm_alloc_2", a2), thm("mem_perm_implies"), thm("perm_order_rules"),
                  int_arith_rule("∀ l2 : Int, ∀ l1 : Int, ∀ h1 : Int, ∀ h2 : Int, ∀ z : Int, l2 <= l1 → h1 <= h2 → l1 <= z && z < h1 → l2 <= z && z < h2")]),
              ]),
              seq([
                gens, @class.asm_cases_tac(tm("(b' : Positive) == b")), asm_rw([]),
                @tactics.try_tac(meson([mp("mem_perm_alloc_2", a1), mp("mem_perm_alloc_3", a1), thm("mem_perm_implies"), thm("perm_order_rules")])),
                meson([mp("mem_perm_alloc_1", a1), mp("mem_perm_alloc_4", a1), mp("mem_perm_alloc_4", a2), mp("mem_mext_perm_inv", h)]),
              ]),
            ])),
          ])
        }),
      ]))),
    ]),
  )
  let free = "∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ m' : Mem, mem_extends(m1, m2) → "
  let _ = lemma(
    "mem_free_left_extends",
    mm + free + "mem_free(m1, b, lo, hi) == SOME(m') → mem_extends(m', m2)",
    seq([
      gens, @tactics.disch_then(h => @tactics.disch_then(f => {
        let inj = inj_match(thm("mem_free_left_inj"), [mp("mem_mext_inj", h), f])
        seq([
          rw([ext, mp("mem_nextblock_free", f), mp("mem_mext_next", h), inj,
            mp("mem_free_perm", f)]),
          meson([mp("mem_mext_perm_inv", h)]),
        ])
      })),
    ]),
  )
  let _ = lemma(
    "mem_free_right_extends",
    mm + free + "mem_free(m2, b, lo, hi) == SOME(m') → (∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m1, b, ofs, k, p) → lo <= ofs && ofs < hi → false) → mem_extends(m1, m')",
    seq([
      gens, @tactics.disch_then(h => @tactics.disch_then(f => {
        let inj = inj_match(thm("mem_free_right_inj"), [mp("mem_mext_inj", h), f])
        let outside = @simp.rewrite_rule(ths([
          thm("inject_id"), @ind_types.injectivity("option"), @pair.thm("PAIR_EQ"),
        ]))(inj)
        seq([
          @tactics.disch_tac,
          rw([ext, mp("mem_nextblock_free", f), mp("mem_mext_next", h)]),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([
              @tactics.match_mp_tac(outside), gens, @tactics.strip_tac, subst_vars(),
              rw([@int.thm("INT_ADD_RID")]), meson([]),
            ]),
            seq([rw([mp("mem_free_perm", f)]), meson([mp("mem_mext_perm_inv", h)])]),
          ])),
        ])
      })),
    ]),
  )
}

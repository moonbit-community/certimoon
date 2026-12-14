// CompCert v3.18, common/Separation.v, parallel updates.
// Copyright INRIA. See separation.mbt for the license.

///|
fn define_minjection() -> Unit raise {
  let args = "∀ j : \{injection_type}, ∀ m0 : Mem, "
  let footprint = (
    #|(b : Positive) => (ofs : Int) => (∃ b0 : Positive, ∃ delta : Int,
    #|  j(b0) == SOME((b, delta)) && mem_perm(m0, b0, ofs - delta, Max, Nonempty))
  )
  let image = def("minjection_image", args + "minjection_image(j, m0) == (\{footprint})")
  let nonempty = lemma("minjection_max_nonempty", (
    #|∀ m : Mem, ∀ b : Positive, ∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission,
    #|mem_perm(m, b, x, k, p) → mem_perm(m, b, x, Max, Nonempty)
  ), meson([thm("mem_perm_max"), thm("mem_perm_implies"),
    @bool.conjunct2(@bool.conjunct2(@bool.conjunct2(thm("perm_order_rules"))))]))
  let mapped = lemma("minjection_image_intro", args + (
    #|∀ b0 : Positive, ∀ b : Positive, ∀ delta : Int, ∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission,
    #|j(b0) == SOME((b, delta)) → mem_perm(m0, b0, x, k, p) → minjection_image(j, m0, b, x + delta)
  ), seq([
    rw([image]), strip(), @tactics.exists_tac(tm("(b0 : Positive)")), @tactics.exists_tac(tm("(delta : Int)")),
    asm_rw([int_arith_rule("∀ x : Int, ∀ d : Int, x + d - d == x")]), meson([nonempty]),
  ]))
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let stable = lemma("minjection_image_invar", args + (
    #|∀ m : Mem, ∀ m' : Mem, mem_inject(j, m0, m) →
    #|mem_unchanged_on(minjection_image(j, m0), m, m') → mem_inject(j, m0, m')
  ), seq([
    gens, @tactics.disch_then(old => @tactics.disch_then(unc => {
      let inj = mp("mem_mi_inj", old)
      let valid = mp("mem_mi_mappedblocks", old)
      let same = mp("mem_unchanged_on_contents", unc)
      let carry = mp("mem_perm_unchanged_on", unc)
      let back = mp("mem_perm_unchanged_on_2", unc)
      let generic = @tactics.thenl(seq([rw([thm("mem_mem_inj")]), @tactics.repeat_tac(@tactics.conj_tac)]), @list.List([
        meson([carry, mapped, mp("mem_mi_perm", inj)]),
        @tactics.accept_tac(mp("mem_mi_align", inj)),
        seq([gens, @tactics.disch_then(map => @tactics.disch_then(perm => {
          let target = inj_match(mp("mem_mi_perm", inj), [map, perm])
          let eq = inj_match(same, [inj_match(mapped, [map, perm]), target])
          rw([eq, inj_match(mp("mem_mi_memval", inj), [map, perm])])
        }))]),
      ]))
      prove_inject_fields([
        generic,
        @tactics.accept_tac(mp("mem_mi_freeblocks", old)),
        meson([valid, mp("mem_valid_block_unchanged_on", unc)]),
        @tactics.accept_tac(mp("mem_mi_no_overlap", old)),
        @tactics.accept_tac(mp("mem_mi_representable", old)),
        meson([mapped, valid, back, mp("mem_mi_perm_inv", old)]),
        @tactics.accept_tac(mp("mem_mi_metadata", old)),
      ])
    })),
  ]))
  sep_assertion("minjection", args, "minjection(j, m0)", "(m : Mem) => mem_inject(j, m0, m)", footprint,
    @tactics.accept_tac(@simp.rewrite_rule(ths([image]))(stable)),
    meson([thm("mem_valid_block_inject_2")]))
}

///|
fn sep_parallel_hyps(
  count : Int, finish : (Array[@kernel.Thm]) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  fn collect(facts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
    if facts.length() == count {
      finish(facts)
    } else {
      @tactics.disch_then(h => collect(facts + [h]))
    }
  }
  collect([])
}

///|
fn sep_parallel_choose(n : Int, h : @kernel.Thm, finish : @tactics.ThmTactic) -> @tactics.Tactic raise {
  if n == 0 { finish(h) } else { @tactics.choose_then(body => sep_parallel_choose(n - 1, body, finish))(h) }
}

///|
fn prove_sep_parallel_access() -> Unit raise {
  let args = "∀ j : \{injection_type}, ∀ m1 : Mem, ∀ m2 : Mem, "
  let vals = "∀ chunk : Memory_chunk, ∀ addr1 : Val, ∀ v1 : Val, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let _ = lemma("loadv_parallel_rule", args + vals + (
    #|∀ addr2 : Val, m_pred(minjection(j, m1), m2) →
    #|mem_loadv(chunk, m1, addr1) == SOME(v1) → val_inject(j, addr1, addr2) →
    #|  (∃ v2 : Val, mem_loadv(chunk, m2, addr2) == SOME(v2) && val_inject(j, v1, v2))
  ), seq([gens, rw([thm("minjection_pred")]), @tactics.match_accept_tac(thm("mem_loadv_inject"))]))
  let addresses = @tactics.prove(tm("∀ j : \{injection_type}, ∀ m1 : Mem, " + vals + (
    #|∀ m1' : Mem, ∀ addr2 : Val, mem_storev(chunk, m1, addr1, v1) == SOME(m1') →
    #|val_inject(j, addr1, addr2) →
    #|  (∃ b : Positive, ∃ b' : Positive, ∃ ofs : Word[64], ∃ d : Int,
    #|    addr1 == Vptr(b, ofs) && addr2 == Vptr(b', integers_add(ofs, integers_repr(d))) &&
    #|    j(b) == SOME((b', d)))
  )), seq([
    gens, @tactics.struct_cases_tac(@bool.ispec(tm("(addr1 : Val)"), @ind_types.cases("val"))),
    rw([thm("mem_storev"), thm("val_inject_ptr_l"), @ind_types.distinctness("option")]),
    @class.cond_cases_tac, rw([@ind_types.distinctness("option")]), meson([]),
  ]))
  let frame = [thm("sepconj_pred"), thm("minjection_pred")]
  let apart = [thm("disjoint_footprint"), thm("minjection_footprint")]
  let _ = lemma("storev_parallel_rule", args + "∀ p : Massert, " + vals + (
    #|∀ m1' : Mem, ∀ addr2 : Val, ∀ v2 : Val, m_pred(sepconj(minjection(j, m1), p), m2) →
    #|mem_storev(chunk, m1, addr1, v1) == SOME(m1') → val_inject(j, addr1, addr2) → val_inject(j, v1, v2) →
    #|  (∃ m2' : Mem, mem_storev(chunk, m2, addr2, v2) == SOME(m2') &&
    #|    m_pred(sepconj(minjection(j, m1'), p), m2'))
  ), seq([
    gens, rw(frame), sep_parallel_hyps(4, h => {
      let fields = @bool.conjuncts_rule(h[0]).to_array()
      let disjoint = @simp.rewrite_rule(ths(apart))(fields[2])
      let lifted = inj_match(thm("mem_storev_mapped_inject"), [fields[0], h[1], h[2], h[3]])
      sep_parallel_choose(4, inj_match(addresses, [h[1], h[2]]), ptrs => {
        let ptr = @bool.conjuncts_rule(ptrs).to_array()
        let before = @equal.subs(ths([ptr[0]]), h[1])
        let back = inj_match(thm("mem_perm_store_2"), [@drule.match_mp(thm("mem_storev_store"))(before)])
        @tactics.choose_then(out => {
          let (stored, inj) = @bool.conj_pair(out)
          let after = @equal.subs(ths([ptr[1]]), stored)
          let outside = @bool.conjunct2(inj_match(thm("event_storev_inject_unchanged"), [fields[0], ptr[2], before, after]))
          seq([
            @tactics.exists_tac(@kernel.rand(@equal.rhs(@kernel.concl(stored)))), rw([stored, inj]),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([
                @tactics.match_mp_tac(@drule.match_mp(thm("m_invar"))(fields[1])),
                @tactics.match_mp_tac(@drule.match_mp(thm("mem_unchanged_on_implies"))(outside)),
                rw([thm("loc_out_of_reach")]), meson([disjoint]),
              ]),
              seq([rw(apart), meson([disjoint, back])]),
            ])),
          ])
        })(lifted)
      })
    }),
  ]))
}

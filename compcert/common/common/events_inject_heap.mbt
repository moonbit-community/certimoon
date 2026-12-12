// CompCert's common/Events.v (v3.18), malloc and free under memory
// injection. The size word below each heap object forces a zero
// displacement when free succeeds. Malloc extends the injection with
// a mapping between the two freshly allocated blocks.

///|
fn prove_event_heap_injections() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let f = "∀ f : \{injection_type}, "
  let mems = "∀ m : Mem, ∀ u : Mem, "
  let blocks = "∀ b : Positive, ∀ b' : Positive, "
  let ints = "∀ lo : Int, ∀ hi : Int, "
  let mapzero = "f(b) == SOME((b', int_of_num(0)))"
  let old = "mem_inject(f, m, u)"
  let next = "mem_inject(f', n, u2)"
  let ext = "inject_incr(f, f')"
  let image = "(∀ k : Positive, !(k == b) → f'(k) == f(k))"
  let fresh = "f'(b) == SOME((b', int_of_num(0)))"
  let alloc = lemma(
    "extcall_alloc_inject",
    f + mems + ints + "∀ n : Mem, ∀ b : Positive, \{old} → mem_alloc(m, lo, hi) == (n, b) → (∃ f' : \{injection_type}, ∃ u2 : Mem, ∃ b' : Positive, mem_alloc(u, lo, hi) == (u2, b') && \{next} && \{ext} && \{fresh} && \{image})",
    seq([gens, @tactics.disch_then(a => @tactics.disch_then(b => {
      let args = ["(f : \{injection_type})", "(m : Mem)", "(u : Mem)", "(lo : Int)", "(hi : Int)", "(n : Mem)", "(b : Positive)", "(lo : Int)", "(hi : Int)"]
      let parallel = @bool.ispecl(@list.List(args.map(tm)), thm("mem_alloc_parallel_inject"))
      let with_alloc = @bool.mp(@bool.mp(parallel, a), b)
      @tactics.accept_tac(@bool.mp(@bool.mp(with_alloc, @bool.ispec(tm("(lo : Int)"), @int.thm("INT_LE_REFL"))), @bool.ispec(tm("(hi : Int)"), @int.thm("INT_LE_REFL"))))
    }))]),
  )
  let sep = lemma(
    "extcall_alloc_inject_separated",
    f + "∀ f' : \{injection_type}, " + mems + ints + "∀ n : Mem, ∀ u2 : Mem, " + blocks + "mem_alloc(m, lo, hi) == (n, b) → mem_alloc(u, lo, hi) == (u2, b') → \{fresh} → \{image} → inject_separated(f, f', m, u)",
    seq([
      gens, @tactics.disch_then(a => @tactics.assume_tac(@drule.match_mp(thm("mem_fresh_block_alloc"))(a))),
      @tactics.disch_then(a => @tactics.assume_tac(@drule.match_mp(thm("mem_fresh_block_alloc"))(a))),
      rw([thm("inject_separated")]), strip(), @class.asm_cases_tac(tm("(b1 : Positive) == b")), subst_vars(),
      meson([@ind_types.injectivity("option"), @pair.thm("PAIR_EQ"), @ind_types.distinctness("option")]),
    ]),
  )
  let hdr = "-size_chunk(mptr)"
  let zero = thm("val_integers_add_repr_zero")
  let add0 = @int.thm("INT_ADD_RID")
  let size = lemma(
    "event_inject_size",
    f + "∀ sz : Word[64], ∀ v : Val, val_inject(f, vptrofs(sz), v) == (v == vptrofs(sz))",
    rw([thm("vptrofs"), thm("archi_ptr64"), thm("val_inject_long_l")]),
  )
  let null = lemma("event_inject_null", f + "∀ v : Val, val_inject(f, vnullptr, v) == (v == vnullptr)", rw([thm("vnullptr"), thm("archi_ptr64"), thm("val_inject_long_l")]))
  let inv = [thm("val_inject_list_cons_l"), thm("val_inject_list_nil"), thm("val_inject_ptr_l"), size, null]
  let start = (name : String) => seq([
    gens, @tactics.disch_tac, @tactics.disch_then(h => event_cases(@simp.rewrite_rule(ths([thm(name + "_cases")]))(h))),
    subst_vars(), @tactics.disch_tac, rw(inv), @tactics.disch_then(event_fields), subst_vars(),
  ])
  let _ = lemma(
    "extcall_malloc_sem_inject", event_inject_body("extcall_malloc_sem", true),
    seq([
      start("extcall_malloc_sem"), event_forward(alloc, 2),
      have("val_inject((f' : \{injection_type}), vptrofs(sz), vptrofs(sz))", rw([size])),
      event_forward(thm("mem_store_mapped_inject"), 4), @tactics.rule_assum_tac(@simp.rewrite_rule(ths([add0]))),
      event_forward(sep, 4),
      @tactics.exists_tac(tm("(f' : \{injection_type})")), @tactics.exists_tac(tm("Vptr((b' : Positive), integers_zero)")),
      @tactics.first_assum(h => {
        let (l, r) = @kernel.dest_eq(@kernel.concl(h))
        if !@basics.aconv(l, tm("mem_store(mptr, (u2 : Mem), (b' : Positive), \{hdr}, vptrofs(sz))")) { raise Failure("target store") }
        @tactics.exists_tac(@kernel.rand(r))
      }),
      asm_rw([]), @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(@list.List([
        seq([@tactics.match_mp_tac(thm("extcall_malloc_sem_rules")), @tactics.exists_tac(tm("(u2 : Mem)")), asm_rw([])]),
        seq([@tactics.exists_tac(tm("(b' : Positive)")), @tactics.exists_tac(tm("int_of_num(0)")), rw([zero])]),
        @tactics.first_assum(h1 => @tactics.first_assum(h2 =>
          @tactics.match_accept_tac(inj_match(thm("extcall_alloc_store_unchanged"), [h1, h2])))),
      ])),
    ]),
  )
  let meta = lemma(
    "extcall_free_metadata",
    f + mems + blocks + "∀ delta : Int, ∀ sz : Word[64], \{old} → f(b) == SOME((b', delta)) → mem_load(mptr, m, b, \{hdr}) == SOME(vptrofs(sz)) → delta == int_of_num(0)",
    seq([gens, @tactics.disch_then(ij => @tactics.disch_then(map => @tactics.disch_then(ld => seq([
      have("mem_perm((m : Mem), b, \{hdr}, Max, Nonempty)",
        meson([@drule.match_mp(thm("mem_load_valid_access"))(ld), thm("mem_valid_access_perm"), thm("mem_perm_implies"), thm("perm_order_rules")])),
      have("\{hdr} < int_of_num(0)", seq([rw([thm("size_chunk_Mptr"), thm("archi_ptr64")]), int_arith()])),
      meson([@drule.match_mp(thm("mem_mi_metadata"))(ij), map]),
    ]))))]),
  )
  let free = lemma(
    "event_free_parallel_inject",
    f + mems + blocks + ints + "∀ n : Mem, \{old} → mem_free(m, b, lo, hi) == SOME(n) → \{mapzero} → (∃ u2 : Mem, mem_free(u, b', lo, hi) == SOME(u2) && mem_inject(f, n, u2) && mem_unchanged_on(loc_unmapped(f), m, n) && mem_unchanged_on(loc_out_of_reach(f, m), u, u2))",
    seq([gens, @tactics.disch_then(ij => @tactics.disch_then(fr => @tactics.disch_then(map => {
      let target = @simp.rewrite_rule(ths([add0]))(inj_match(thm("mem_free_parallel_inject"), [ij, fr, map]))
      let excluded = @simp.rewrite_rule(ths([add0]))(inj_match(thm("event_mapped_interval"), [map, @drule.match_mp(thm("extcall_free_in_bounds"))(fr)]))
      seq([event_fields(target), @tactics.assume_tac(fr),
        meson([thm("mem_free_unchanged_on"), @drule.match_mp(thm("event_mapped_location"))(map), excluded])])
    })))]),
  )
  let _ = lemma(
    "extcall_free_sem_inject", event_inject_body("extcall_free_sem", false),
    seq([start("extcall_free_sem"), @tactics.first(@list.List([
      seq([@tactics.exists_tac(tm("Vundef")), @tactics.exists_tac(tm("(m1' : Mem)")), asm_rw([thm("val_inject_undef_l"), thm("mem_unchanged_on_refl"), @bool.conjunct2(thm("extcall_free_sem_rules"))]), @tactics.no_tac]),
      seq([
        event_forward(meta, 3), subst_vars(), rw([zero]), event_forward(thm("mem_load_inject"), 3), event_forward(free, 3),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([add0, size]))), subst_vars(),
        @tactics.exists_tac(tm("Vundef")), @tactics.exists_tac(tm("(u2 : Mem)")), asm_rw([thm("val_inject_undef_l")]),
        @tactics.match_mp_tac(@bool.conjunct1(thm("extcall_free_sem_rules"))), @tactics.exists_tac(tm("(sz : Word[64])")), asm_rw([]),
      ]),
    ]))]),
  )
}

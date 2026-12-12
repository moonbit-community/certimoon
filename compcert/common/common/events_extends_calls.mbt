// CompCert's common/Events.v (v3.18), ec_mem_extends for the remaining
// concrete operations and the external_call dispatcher.

///|
/// Apply the operation theorem to matching hypotheses, then unpack
/// the fresh witnesses and their properties.
fn event_forward(rule : @kernel.Thm, count : Int) -> @tactics.Tactic {
  if count == 0 {
    g => event_fields(rule)(g)
  } else {
    @tactics.first_assum(h => event_forward(@drule.match_mp(rule)(h), count - 1))
  }
}

///|
fn prove_external_call_extends() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let al = lemma(
    "extcall_alloc_extends",
    "∀ m : Mem, ∀ u : Mem, ∀ lo : Int, ∀ hi : Int, ∀ m2 : Mem, ∀ b : Positive, mem_extends(m, u) → mem_alloc(m, lo, hi) == (m2, b) → (∃ u2 : Mem, mem_alloc(u, lo, hi) == (u2, b) && mem_extends(m2, u2))",
    meson([thm("mem_alloc_extends"), @int.thm("INT_LE_REFL")]),
  )
  let allocate = lemma(
    "extcall_alloc_store_extends",
    "∀ m : Mem, ∀ u : Mem, ∀ lo : Int, ∀ hi : Int, ∀ m2 : Mem, ∀ b : Positive, ∀ chunk : Memory_chunk, ∀ ofs : Int, ∀ v : Val, ∀ m3 : Mem, mem_extends(m, u) → mem_alloc(m, lo, hi) == (m2, b) → mem_store(chunk, m2, b, ofs, v) == SOME(m3) → (∃ u2 : Mem, ∃ u3 : Mem, mem_alloc(u, lo, hi) == (u2, b) && mem_store(chunk, u2, b, ofs, v) == SOME(u3) && mem_extends(m3, u3) && mem_unchanged_on(loc_out_of_bounds(m), u, u3))",
    seq([strip(), event_forward(al, 2),
      meson([thm("mem_store_within_extends"), thm("lessdef_same"), thm("extcall_alloc_store_unchanged")])]),
  )
  let fre = lemma(
    "extcall_free_extends",
    "∀ m : Mem, ∀ u : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ m2 : Mem, mem_extends(m, u) → mem_free(m, b, lo, hi) == SOME(m2) → (∃ u2 : Mem, mem_free(u, b, lo, hi) == SOME(u2) && mem_extends(m2, u2) && mem_unchanged_on(loc_out_of_bounds(m), u, u2))",
    seq([strip(), event_forward(thm("mem_free_parallel_extends"), 2),
      meson([thm("mem_free_unchanged_on"), thm("extcall_free_in_bounds")])]),
  )
  let copy = lemma(
    "extcall_copy_extends",
    "∀ m : Mem, ∀ u : Mem, ∀ s : Positive, ∀ src : Int, ∀ n : Int, ∀ d : Positive, ∀ dst : Int, ∀ bytes : List[Memval], ∀ m2 : Mem, mem_extends(m, u) → mem_loadbytes(m, s, src, n) == SOME(bytes) → mem_storebytes(m, d, dst, bytes) == SOME(m2) → (∃ bytes2 : List[Memval], ∃ u2 : Mem, mem_loadbytes(u, s, src, n) == SOME(bytes2) && mem_storebytes(u, d, dst, bytes2) == SOME(u2) && mem_extends(m2, u2) && mem_unchanged_on(loc_out_of_bounds(m), u, u2))",
    seq([
      strip(), @tactics.first_assum(h => @tactics.assume_tac(mp("extcall_storebytes_in_bounds", h))),
      event_forward(thm("mem_loadbytes_extends"), 2), event_forward(thm("mem_storebytes_within_extends"), 3),
      @tactics.first_assum(h => @tactics.assume_tac(mp("list_forall2_length", h))),
      @tactics.exists_tac(tm("(bytes2 : List[Memval])")), @tactics.exists_tac(tm("(m2' : Mem)")), asm_rw([]),
      @tactics.first_assum(h => @tactics.match_mp_tac(mp("mem_storebytes_unchanged_on", h))), meson([]),
    ]),
  )
  let ptr = [thm("vptrofs"), thm("vnullptr"), thm("archi_ptr64"), @ind_types.distinctness("val"), @equal.gsym(@ind_types.distinctness("val"))]
  let fixed = @tactics.prove(tm("(∀ n : Word[64], !(Vundef == vptrofs(n)) && !(vptrofs(n) == Vundef)) && !(Vundef == vnullptr) && !(vnullptr == Vundef)"), rw(ptr))
  let ld = thm("val_lessdef_iff")
  let lessdef_refl = thm("lessdef_same")
  let uc = thm("mem_unchanged_on_refl")
  let start = (op : String) => seq([
    gens, @tactics.disch_then(h => event_cases(@simp.rewrite_rule(ths([thm(op + "_cases")]))(h))),
    subst_vars(), @tactics.disch_tac,
  ])
  let fixed_args = @tactics.disch_then(h => seq([
    @tactics.mp_tac(mp("lessdef_list_inv", h)), rw([@lists.thm("MEM"), fixed, @ind_types.distinctness("val"), @equal.gsym(@ind_types.distinctness("val"))]),
    @tactics.disch_then(h => @tactics.subst_all_tac(@equal.sym(h))),
  ]))
  let malloc = lemma("extcall_malloc_sem_extends", extcall_extends_body("extcall_malloc_sem"),
    seq([start("extcall_malloc_sem"), fixed_args, event_forward(allocate, 3),
      @tactics.exists_tac(tm("Vptr((b : Positive), integers_zero)")), @tactics.exists_tac(tm("(u3 : Mem)")),
      asm_rw([ld]), @tactics.match_mp_tac(thm("extcall_malloc_sem_rules")), @tactics.exists_tac(tm("(u2 : Mem)")), asm_rw([])]))
  let size_fixed = @tactics.prove(tm("∀ sz : Word[64], ∀ v : Val, val_lessdef(vptrofs(sz), v) → v == vptrofs(sz)"), seq([rw([ld, fixed]), meson([])]))
  let free = lemma("extcall_free_sem_extends", extcall_extends_body("extcall_free_sem"),
    seq([start("extcall_free_sem"), fixed_args, @tactics.first(@list.List([
      meson([thm("extcall_free_sem_rules"), uc, lessdef_refl]),
      seq([event_forward(thm("mem_load_extends"), 2), event_forward(fre, 2), event_forward(size_fixed, 1), subst_vars(),
        @tactics.exists_tac(tm("Vundef")), @tactics.exists_tac(tm("(u2 : Mem)")), asm_rw([ld]),
        @tactics.match_mp_tac(@bool.conjunct1(thm("extcall_free_sem_rules"))), @tactics.exists_tac(tm("(sz : Word[64])")), asm_rw([])]),
    ]))]))
  let memcpy = lemma("extcall_memcpy_sem_extends", "∀ sz : Int, ∀ al : Int, " + extcall_extends_body("extcall_memcpy_sem(sz, al)"),
    seq([start("extcall_memcpy_sem"), fixed_args, event_forward(copy, 3),
      @tactics.exists_tac(tm("Vundef")), @tactics.exists_tac(tm("(u2 : Mem)")), asm_rw([ld]),
      @tactics.match_mp_tac(thm("extcall_memcpy_sem_rules")), @tactics.exists_tac(tm("(bytes2 : List[Memval])")), asm_rw([])]))
  let simple = (op : String, params : String, q : String, facts : Array[@kernel.Thm]) =>
    lemma(op + "_extends", q + extcall_extends_body(op + params),
      seq([start(op), @tactics.disch_tac, meson([thm(op + "_rules"), lessdef_refl, uc] + facts)]))
  let annot = simple("extcall_annot_sem", "(txt, targs)", "∀ txt : List[Char], ∀ targs : List[Typ], ", [thm("eventval_list_match_lessdef")])
  let anno_val = lemma("extcall_annot_val_sem_extends", "∀ txt : List[Char], ∀ targ : Typ, " + extcall_extends_body("extcall_annot_val_sem(txt, targ)"),
    seq([start("extcall_annot_val_sem"), rw([thm("val_lessdef_list_cons_l"), thm("val_lessdef_list_nil")]), strip(), subst_vars(), meson([thm("extcall_annot_val_sem_rules"), thm("eventval_match_lessdef"), uc])]))
  let debug = simple("extcall_debug_sem", "", "", [])
  let known = simple("known_builtin_sem", "(bf)", "∀ bf : Builtin_function, ", [thm("builtin_function_sem_lessdef")])
  let abs = ["external_functions", "inline_assembly"].map(name =>
    @bool.gen_all(@drule.match_mp(thm("ec_mem_extends"))(@bool.spec_all(thm(name + "_properties")))))
  let all = [malloc, free, memcpy, annot, anno_val, debug, known, thm("volatile_load_sem_extends"), thm("volatile_store_sem_extends")] + abs
  let _ = lemma("external_call_mem_extends", "∀ ef : External_function, " + extcall_extends_body("external_call(ef)"),
    seq([@tactics.gen_tac, split_external_call(), @tactics.first(@list.List(all.map(h => @tactics.match_accept_tac(h))))]))
}

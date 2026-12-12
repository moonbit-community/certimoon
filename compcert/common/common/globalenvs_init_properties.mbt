// CompCert's common/Globalenvs.v (v3.18), next-block and permission
// properties of initialization. store_zeros and initializer stores
// preserve both the allocation frontier and the entire permission map.

///|
/// Split the Coq match on an operation and retain its result equation.
fn genv_init_cases(op : String, cases : @kernel.Thm) -> @tactics.Tactic {
  g => {
    let t = @basics.find_term(t => {
      let (head, _) = @basics.strip_comb(t)
      @kernel.is_const(head) && @kernel.dest_const(head).0 == op
    }, g.1)
    @tactics.strip_assume_tac(@bool.ispec(t, cases))(g)
  }
}

///|
fn prove_genv_init_properties() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let opt = @ind_types.cases("option")
  let inj = @ind_types.injectivity("option")
  let dist = @ind_types.distinctness("option")
  let loc = "∀ m : Mem, ∀ b : Positive, ∀ p : Int, "
  let ge = "∀ ge : Genv[F, V], "
  let next = "mem_nextblock(m1) == mem_nextblock(m)"
  let fields = next + " && mem_access(m1) == mem_access(m)"
  let stnext = thm("mem_nextblock_store")
  let staccess = thm("mem_store_access")
  let by_store = (h : @kernel.Thm) => rw([@drule.match_mp(stnext)(h), @drule.match_mp(staccess)(h)])
  let by_ih = @tactics.disch_then(h => @tactics.first_assum(ih => rw([@drule.match_mp(ih)(h)])))
  let by_equal = seq([strip(), subst_vars(), rw([])])
  let zero_nat = lemma(
    "genv_store_zeros_nat_fields",
    "∀ n : Num, \{loc}∀ m1 : Mem, store_zeros_nat(n, m, b, p) == SOME(m1) → \{fields}",
    @tactics.thenl(@nums.induct_tac, @list.List([
      seq([rw([thm("store_zeros_nat"), inj]), by_equal]),
      seq([
        gens, rw([thm("store_zeros_nat")]), genv_init_cases("mem_store", opt), asm_rw([dist]),
        by_ih, @tactics.first_assum(h => by_store(h)),
      ]),
    ])),
  )
  let zero_prefix = loc + "∀ n : Int, ∀ m1 : Mem, store_zeros(m, b, p, n) == SOME(m1) → "
  let zero_fields = lemma(
    "genv_store_zeros_fields", zero_prefix + fields,
    seq([rw([thm("store_zeros")]), meson([zero_nat])]),
  )
  let datum_prefix = ge + "∀ i : Init_data, " + loc + "∀ m1 : Mem, genv_store_init_data(ge, m, b, p, i) == SOME(m1) → "
  let datum_fields = lemma(
    "genv_store_init_data_fields", datum_prefix + fields,
    seq([
      gens, @tactics.struct_cases_tac(@bool.ispec(tm("(i : Init_data)"), @ind_types.cases("init_data"))),
      rw([thm("genv_store_init_data"), inj]),
      @tactics.try_tac(seq([genv_init_cases("genv_find_symbol", opt), asm_rw([dist])])),
      @tactics.first(@list.List([@tactics.disch_then(h => by_store(h)), by_equal])),
    ]),
  )
  let list_prefix = ge + "∀ il : List[Init_data], " + loc + "∀ m1 : Mem, genv_store_init_data_list(ge, m, b, p, il) == SOME(m1) → "
  let list_fields = lemma(
    "genv_store_init_data_list_fields", list_prefix + fields,
    seq([@tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
      seq([rw([thm("genv_store_init_data_list"), inj]), by_equal]),
      seq([
        gens, rw([thm("genv_store_init_data_list")]), genv_init_cases("genv_store_init_data", opt),
        asm_rw([dist]), by_ih, @tactics.first_assum(h => rw([@drule.match_mp(datum_fields)(h)])),
      ]),
    ]))]),
  )
  let unchanged = "(∀ b' : Positive, ∀ q : Int, ∀ k : Perm_kind, ∀ prm : Permission, mem_perm(m, b', q, k, prm) == mem_perm(m1, b', q, k, prm))"
  let project = (rule : @kernel.Thm, facts : Array[@kernel.Thm]) => seq([
    gens, @tactics.disch_then(h => rw([@drule.match_mp(rule)(h)] + facts)),
  ])
  let zero_next = lemma("genv_store_zeros_nextblock", zero_prefix + next, project(zero_fields, []))
  let list_next = lemma("genv_store_init_data_list_nextblock", list_prefix + next, project(list_fields, []))
  let _ = lemma("genv_store_zeros_perm", zero_prefix + unchanged, project(zero_fields, [thm("mem_perm")]))
  let _ = lemma("genv_store_init_data_perm", datum_prefix + unchanged, project(datum_fields, [thm("mem_perm")]))
  let _ = lemma("genv_store_init_data_list_perm", list_prefix + unchanged, project(list_fields, [thm("mem_perm")]))
  let by = (rule : @kernel.Thm) => @tactics.first_assum(h => rw([@drule.match_mp(rule)(h)]))
  let one = lemma(
    "genv_alloc_global_nextblock",
    ge + "∀ ig : (Positive, Globdef[F, V]), ∀ m : Mem, ∀ m1 : Mem, genv_alloc_global(ge, m, ig) == SOME(m1) → mem_nextblock(m1) == pos_succ(mem_nextblock(m))",
    seq([
      gens, rw([thm("genv_alloc_global")]),
      @tactics.struct_cases_tac(@bool.ispec(tm("SND((ig : (Positive, Globdef[F, V])))"), @ind_types.cases("globdef"))), rw([]),
      genv_init_cases("mem_alloc", @pair.thm("PAIR_SURJECTIVE")), asm_rw([]),
      @tactics.try_tac(seq([
        genv_init_cases("store_zeros", opt), asm_rw([dist]),
        genv_init_cases("genv_store_init_data_list", opt), asm_rw([dist]),
      ])),
      @tactics.disch_then(h => rw([@drule.match_mp(thm("mem_nextblock_drop"))(h)])),
      @tactics.try_tac(seq([by(list_next), by(zero_next)])), by(thm("mem_nextblock_alloc")),
    ]),
  )
  let all = lemma(
    "genv_alloc_globals_nextblock",
    ge + "∀ gl : List[(Positive, Globdef[F, V])], ∀ m : Mem, ∀ m1 : Mem, genv_alloc_globals(ge, m, gl) == SOME(m1) → mem_nextblock(m1) == genv_advance_next(gl, mem_nextblock(m))",
    seq([
      rw([thm("genv_advance_next")]), @tactics.gen_tac,
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        seq([rw([thm("genv_alloc_globals"), thm("fold_left"), inj]), by_equal]),
        seq([
          gens, rw([thm("genv_alloc_globals"), thm("fold_left")]), genv_init_cases("genv_alloc_global", opt),
          asm_rw([dist]), by_ih, by(one),
        ]),
      ])),
    ]),
  )
  let _ = lemma(
    "genv_init_mem_genv_next",
    "∀ p : Program[F, V], ∀ m : Mem, genv_init_mem(p) == SOME(m) → genv_next(genv_globalenv(p)) == mem_nextblock(m)",
    seq([
      gens, rw([thm("genv_init_mem")]), @tactics.disch_then(h => rw([
        @drule.match_mp(all)(h), thm("mem_nextblock_empty"), thm("genv_globalenv"),
        thm("genv_next_add_globals"), thm("genv_empty_genv_fields"),
      ])),
    ]),
  )
}

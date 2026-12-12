// CompCert's common/Globalenvs.v (v3.18), freshness and INITMEM_INJ.
// The symbol hypothesis is explicit on the lemmas that use it. The
// pointer case uses the HOL conditional in mem_flat_inj in place of
// Coq's pred_dec_true. genv_store_zeros_nat_neutral is the induction
// over the natural-number representation of store_zeros.

///|
fn prove_genv_init_freshness() -> Unit raise {
  let prefix = "∀ p : Program[F, V], "
  let env = "genv_globalenv(p)"
  let success = "∀ m : Mem, genv_init_mem(p) == SOME(m) → "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let fresh = (lookup : String, bound : String) => seq([
    gens,
    @tactics.disch_then(h => rw([thm("mem_valid_block"), @equal.gsym(@drule.match_mp(thm("genv_init_mem_genv_next"))(h)), thm(lookup)])),
    meson([thm(bound)]),
  ])
  let _ = lemma(
    "genv_find_symbol_not_fresh",
    prefix + "∀ id : Positive, ∀ b : Positive, " + success + "genv_find_symbol(\{env}, id) == SOME(b) → mem_valid_block(m, b)",
    fresh("genv_find_symbol", "genv_symb_range"),
  )
  let def_fresh = lemma(
    "genv_find_def_not_fresh",
    prefix + "∀ b : Positive, ∀ g : Globdef[F, V], " + success + "genv_find_def(\{env}, b) == SOME(g) → mem_valid_block(m, b)",
    fresh("genv_find_def", "genv_defs_range"),
  )
  let _ = lemma(
    "genv_find_funct_ptr_not_fresh",
    prefix + "∀ b : Positive, ∀ f : F, " + success + "genv_find_funct_ptr(\{env}, b) == SOME(f) → mem_valid_block(m, b)",
    seq([rw([thm("genv_find_funct_ptr_iff")]), meson([def_fresh])]),
  )
  let _ = lemma(
    "genv_find_var_info_not_fresh",
    prefix + "∀ b : Positive, ∀ gv : Globvar[V], " + success + "genv_find_var_info(\{env}, b) == SOME(gv) → mem_valid_block(m, b)",
    seq([rw([thm("genv_find_var_info_iff")]), meson([def_fresh])]),
  )
}

///|
fn prove_genv_init_inject() -> Unit raise {
  let ge = "∀ ge : Genv[F, V], "
  let thr = "∀ thr : Positive, "
  let sym = "(∀ id : Positive, ∀ b : Positive, genv_find_symbol(ge, id) == SOME(b) → plt(b, thr))"
  let section = ge + thr + sym + " → "
  let loc = "∀ m : Mem, ∀ b : Positive, ∀ p : Int, "
  let glob = "(Positive, Globdef[F, V])"
  let gl = "∀ gl : List[\{glob}], "
  let mems = "∀ m : Mem, ∀ m' : Mem, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let opt = @ind_types.cases("option")
  let dist = @ind_types.distinctness("option")
  let inj = @ind_types.injectivity("option")
  let v_inj = thm("val_inject_rules")
  let store = thm("mem_store_inject_neutral")
  let neutral = "mem_inject_neutral(thr, m) → plt(b, thr) → "
  let result = "mem_inject_neutral(thr, m')"
  let z_nat = thm("store_zeros_nat")
  let z = lemma(
    "genv_store_zeros_nat_neutral",
    thr + "∀ n : Num, " + loc + "∀ m' : Mem, " + neutral + "store_zeros_nat(n, m, b, p) == SOME(m') → " + result,
    seq([@tactics.gen_tac, @tactics.thenl(@nums.induct_tac, @list.List([
      seq([rw([z_nat, inj]), strip(), subst_vars(), asm_rw([])]),
      seq([
        gens, rw([z_nat]), genv_init_cases("mem_store", opt), asm_rw([dist]),
        @tactics.disch_tac, @tactics.disch_tac,
        @tactics.disch_then(h => seq([
          @tactics.assume_tac(h),
          genv_result("mem_store", step => meson([@drule.match_mp(store)(step), thm("vzero"), v_inj])),
        ])),
      ]),
    ]))]),
  )
  let zeros = lemma(
    "genv_store_zeros_neutral",
    thr + loc + "∀ n : Int, ∀ m' : Mem, " + neutral + "store_zeros(m, b, p, n) == SOME(m') → " + result,
    seq([rw([thm("store_zeros")]), meson([z])]),
  )
  let one = lemma(
    "genv_store_init_data_neutral",
    section + "(" + loc + "∀ i : Init_data, ∀ m' : Mem, " + neutral + "genv_store_init_data(ge, m, b, p, i) == SOME(m') → " + result + ")",
    seq([
      gens, @tactics.disch_tac, gens,
      @tactics.struct_cases_tac(@bool.ispec(tm("(i : Init_data)"), @ind_types.cases("init_data"))),
      rw([thm("genv_store_init_data"), inj]), @tactics.try_tac(seq([
        genv_init_cases("genv_find_symbol", opt), asm_rw([dist]),
      ])),
      @tactics.disch_tac, @tactics.disch_tac,
      @tactics.first(@list.List([
        @tactics.disch_then(h => seq([
          @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(@drule.match_mp(store)(h))), asm_rw([v_inj]),
          rw([thm("val_inject_ptr_l")]),
          @tactics.exists_tac(tm("(a : Positive)")), @tactics.exists_tac(tm("int_of_num(0)")),
          rw([@equal.gsym(thm("integers_zero")), thm("integers_add_zero"), thm("mem_flat_inj")]),
          @class.cond_cases_tac, asm_rw([]), meson([]),
        ])),
        seq([strip(), subst_vars(), asm_rw([])]),
      ])),
    ]),
  )
  let stores = thm("genv_store_init_data_list")
  let many = lemma(
    "genv_store_init_data_list_neutral",
    section + "(∀ b : Positive, ∀ il : List[Init_data], ∀ m : Mem, ∀ p : Int, ∀ m' : Mem, " + neutral + "genv_store_init_data_list(ge, m, b, p, il) == SOME(m') → " + result + ")",
    seq([gens, @tactics.disch_tac, @tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
      seq([rw([stores, inj]), strip(), subst_vars(), asm_rw([])]),
      seq([
        gens, rw([stores]), genv_init_cases("genv_store_init_data", opt), asm_rw([dist]),
        strip(), meson([one]),
      ]),
    ]))]),
  )
  let single = lemma(
    "genv_alloc_global_neutral",
    section + "(∀ idg : \{glob}, " + mems + "genv_alloc_global(ge, m, idg) == SOME(m') → mem_inject_neutral(thr, m) → plt(mem_nextblock(m), thr) → " + result + ")",
    seq([
      gens, @tactics.disch_tac, gens, genv_alloc_steps(),
      @tactics.disch_then(drop => genv_result("mem_alloc", alloc => seq([
        @tactics.disch_tac, @tactics.disch_tac,
        have("plt((y : Positive), (thr : Positive))", asm_rw([@drule.match_mp(thm("mem_alloc_result"))(alloc)])),
        @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(@drule.match_mp(thm("mem_drop_inject_neutral"))(drop))),
        asm_rw([]),
        @tactics.try_tac(genv_result("genv_store_init_data_list", data =>
          genv_result("store_zeros", z => meson([many, zeros, data, z, @drule.match_mp(thm("mem_alloc_inject_neutral"))(alloc)])))),
        meson([@drule.match_mp(thm("mem_alloc_inject_neutral"))(alloc)]),
      ]))),
    ]),
  )
  let advance = lemma(
    "genv_advance_next_le",
    gl + "∀ x : Positive, ple(x, genv_advance_next(gl, x))",
    seq([
      rw([thm("genv_advance_next")]), @lists.list_induct_tac, rw([thm("fold_left"), thm("Ple_refl")]),
      meson([thm("Ple_succ"), thm("Ple_trans")]),
    ]),
  )
  let allocs = thm("genv_alloc_globals")
  let fold = @simp.rewrite_rule(ths([thm("genv_advance_next"), thm("fold_left")]))(advance)
  let all = lemma(
    "genv_alloc_globals_neutral",
    section + "(" + gl + mems + "genv_alloc_globals(ge, m, gl) == SOME(m') → mem_inject_neutral(thr, m) → ple(mem_nextblock(m'), thr) → " + result + ")",
    seq([gens, @tactics.disch_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
      seq([rw([allocs, inj]), strip(), subst_vars(), asm_rw([])]),
      seq([
        gens, rw([allocs]), genv_init_cases("genv_alloc_global", opt), asm_rw([dist]),
        @tactics.disch_then(h => seq([
          @tactics.first_assum(ih => @tactics.assume_tac(@drule.match_mp(ih)(h))),
          @tactics.assume_tac(@drule.match_mp(thm("genv_alloc_globals_nextblock"))(h)),
        ])),
        genv_result("genv_alloc_global", h => seq([
          @tactics.disch_tac, @tactics.disch_tac,
          have("ple(mem_nextblock((a : Mem)), mem_nextblock((m' : Mem)))", seq([
            asm_rw([thm("genv_advance_next")]), meson([fold]),
          ])),
          have("plt(mem_nextblock((m : Mem)), (thr : Positive))", meson([
            @drule.match_mp(thm("genv_alloc_global_nextblock"))(h), thm("Plt_succ"), thm("Plt_Ple_trans"), thm("Ple_trans"),
          ])),
          meson([single]),
        ])),
      ]),
    ]))]),
  )
  let _ = lemma(
    "genv_initmem_inject",
    "∀ p : Program[F, V], ∀ m : Mem, genv_init_mem(p) == SOME(m) → mem_inject(mem_flat_inj(mem_nextblock(m)), m, m)",
    seq([
      gens, @tactics.disch_tac, @tactics.match_mp_tac(thm("mem_neutral_inject")),
      have("∀ id : Positive, ∀ b : Positive, genv_find_symbol(genv_globalenv((p : Program[F, V])), id) == SOME(b) → plt(b, mem_nextblock((m : Mem)))",
        meson([@simp.rewrite_rule(ths([thm("mem_valid_block")]))(thm("genv_find_symbol_not_fresh"))])),
      meson([all, thm("genv_init_mem"), thm("mem_empty_inject_neutral"), thm("Ple_refl")]),
    ]),
  )
}

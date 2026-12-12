// CompCert's common/Globalenvs.v (v3.18), globals_initialized and the
// initial-memory characterization. The proof separates the new block
// from the previously allocated blocks, as in alloc_global_initialized.
// genv_alloc_global_initialized_block and genv_initialized_block_unchanged
// give those two cases.

///|
fn genv_initialized_block(env : String, mem : String, block : String, gd : String) -> String {
  let z0 = "int_of_num(0)"
  let sz = "init_data_list_size(gvar_init(v))"
  let all = "∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(\{mem}, \{block}, ofs, k, p) → "
  "match \{gd} { Gfun(f) => mem_perm(\{mem}, \{block}, \{z0}, Cur, Nonempty) && (\{all}ofs == \{z0} && p == Nonempty); Gvar(v) => mem_range_perm(\{mem}, \{block}, \{z0}, \{sz}, Cur, genv_perm_globvar(v)) && (\{all}\{z0} <= ofs && ofs < \{sz} && perm_order(genv_perm_globvar(v), p)) && (!gvar_volatile(v) → genv_load_store_init_data(\{env}, \{mem}, \{block}, \{z0}, gvar_init(v))) && (!gvar_volatile(v) → mem_loadbytes(\{mem}, \{block}, \{z0}, \{sz}) == SOME(genv_bytes_of_init_data_list(\{env}, gvar_init(v)))) }"
}

///|
fn define_genv_initialized() -> Unit raise {
  let _ = def(
    "genv_globals_initialized",
    "∀ ge : Genv[F, V], ∀ g : Genv[F, V], ∀ m : Mem, genv_globals_initialized(ge, g, m) == (∀ b : Positive, ∀ gd : Globdef[F, V], genv_find_def(g, b) == SOME(gd) → \{genv_initialized_block("ge", "m", "b", "gd")})",
  )
}

///|
fn prove_genv_initialized() -> Unit raise {
  let ge = "∀ ge : Genv[F, V], "
  let env = "∀ g : Genv[F, V], "
  let mems = "∀ m : Mem, ∀ m' : Mem, "
  let glob = "(Positive, Globdef[F, V])"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let z0 = "int_of_num(0)"
  let z1 = "int_of_num(1)"
  let range = thm("mem_range_perm")
  let initialized = thm("genv_globals_initialized")
  let lsi = thm("genv_load_store_init_data")
  let read_zero = thm("genv_read_as_zero")
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let unc = "((b0 : Positive) => (ofs : Int) => T)"
  let keep_load = lemma(
    "genv_load_store_init_data_invariant",
    ge + mems + "∀ b : Positive, (∀ chunk : Memory_chunk, ∀ ofs : Int, mem_load(chunk, m', b, ofs) == mem_load(chunk, m, b, ofs)) → (∀ il : List[Init_data], ∀ p : Int, genv_load_store_init_data(ge, m, b, p, il) → genv_load_store_init_data(ge, m', b, p, il))",
    seq([
      gens, @tactics.disch_tac, @lists.list_induct_tac, rw([lsi]), gens,
      @tactics.struct_cases_tac(@bool.ispec(tm("(h : Init_data)"), @ind_types.cases("init_data"))),
      asm_rw([read_zero]), meson([]),
    ]),
  )
  let keep_block = lemma(
    "genv_initialized_block_unchanged",
    ge + mems + "∀ b : Positive, ∀ gd : Globdef[F, V], mem_unchanged_on(\{unc}, m, m') → mem_valid_block(m, b) → (\{genv_initialized_block("ge", "m", "b", "gd")}) → (\{genv_initialized_block("ge", "m'", "b", "gd")})",
    seq([
      gens, @tactics.disch_then(unch => @tactics.disch_then(valid => {
        let unchanged = (rule : String) => {
          let step = @simp.rewrite_rule(ths([]))(mp(rule, unch))
          @drule.match_mp(step)(valid)
        }
        let perm = unchanged("mem_unchanged_on_perm")
        let bytes = unchanged("mem_loadbytes_unchanged_on_1")
        let loads = unchanged("mem_load_unchanged_on_1")
        let reads = @bool.mp(@bool.specl(@list.List([
          tm("(ge : Genv[F, V])"), tm("(m : Mem)"), tm("(m' : Mem)"), tm("(b : Positive)"),
        ]), keep_load), loads)
        seq([
          @tactics.struct_cases_tac(@bool.ispec(tm("(gd : Globdef[F, V])"), @ind_types.cases("globdef"))),
          rw([range, @equal.gsym(perm), bytes]), meson([reads]),
        ])
      })),
    ]),
  )
  let new_block = lemma(
    "genv_alloc_global_initialized_block",
    ge + "∀ ig : \{glob}, " + mems + "genv_alloc_global(ge, m, ig) == SOME(m') → (\{genv_initialized_block("ge", "m'", "mem_nextblock(m)", "SND(ig)")})",
    seq([
      gens, genv_alloc_steps(), @tactics.disch_then(drop => genv_result("mem_alloc", alloc => {
        let acquire = mp("mem_perm_drop_1", drop)
        let order = mp("mem_perm_drop_2", drop)
        let previous = mp("mem_perm_drop_4", drop)
        let bounds = mp("mem_perm_alloc_3", alloc)
        let block = show(@pair.dest_pair(@kernel.rand(@kernel.concl(alloc))).1)
        seq([
          rw([@equal.gsym(mp("mem_alloc_result", alloc)), range]),
          @tactics.first(@list.List([
            genv_result("store_zeros", zeros => genv_result("genv_store_init_data_list", stores => {
              let sz = "init_data_list_size(gvar_init((a : Globvar[V])))"
              let before = show(@kernel.rand(@kernel.rand(@kernel.concl(stores))))
              let zperm = mp("genv_store_zeros_perm", zeros)
              let sperm = mp("genv_store_init_data_list_perm", stores)
              let permission = have("perm_order(genv_perm_globvar((a : Globvar[V])), Readable)", seq([
                asm_rw([thm("genv_perm_globvar")]), @class.cond_cases_tac, rw([thm("perm_order_rules")]),
              ]))
              @tactics.thenl(@tactics.conj_tac, @list.List([
                meson([acquire]),
                @tactics.thenl(@tactics.conj_tac, @list.List([
                  seq([
                    gens, @tactics.disch_tac,
                    have("\{z0} <= (ofs : Int) && ofs < \{sz}", meson([bounds, previous, zperm, sperm])),
                    meson([order]),
                  ]),
                  @tactics.thenl(@tactics.conj_tac, @list.List([
                    seq([
                      @tactics.disch_tac, permission,
                      have("∀ chunk : Memory_chunk, ∀ ofs : Int, mem_load(chunk, (m' : Mem), \{block}, ofs) == mem_load(chunk, \{before}, \{block}, ofs)", meson([mp("mem_load_drop", drop)])),
                      @tactics.pop_assum(eq => {
                        let reads = @bool.specl(@list.List([
                          tm("(ge : Genv[F, V])"), tm(before), tm("(m' : Mem)"), tm(block),
                        ]), keep_load)
                        meson([@bool.mp(reads, eq), mp("genv_store_init_data_list_charact", stores), mp("genv_store_zeros_read_as_zero", zeros)])
                      }),
                    ]),
                    seq([
                      @tactics.disch_tac, permission, asm_simp([mp("mem_loadbytes_drop", drop)]),
                      meson([mp("genv_store_init_data_list_loadbytes", stores), mp("genv_store_zeros_loadbytes", zeros)]),
                    ]),
                  ])),
                ])),
              ]))
            })),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([@tactics.match_mp_tac(acquire), int_arith()]),
              seq([
                gens, @tactics.disch_tac,
                have("\{z0} <= (ofs : Int) && ofs < \{z1}", meson([bounds, previous])),
                @tactics.thenl(@tactics.conj_tac, @list.List([
                  meson([int_arith_rule("∀ ofs : Int, \{z0} <= ofs && ofs < \{z1} → ofs == \{z0}")]),
                  seq([
                    have("perm_order(Nonempty, (p : Permission))", meson([order])),
                    @tactics.pop_assum(h => @tactics.mp_tac(h)),
                    rw([thm("perm_order_cases")]),
                    meson([@ind_types.distinctness("permission")]),
                  ]),
                ])),
              ]),
            ])),
          ])),
        ])
      })),
    ]),
  )
  let add = thm("genv_add_global_fields")
  let find = thm("genv_find_def")
  let alloc_step = lemma(
    "genv_alloc_global_initialized",
    ge + env + "∀ m : Mem, ∀ id : Positive, ∀ gd : Globdef[F, V], ∀ m' : Mem, genv_next(g) == mem_nextblock(m) → genv_alloc_global(ge, m, (id, gd)) == SOME(m') → genv_globals_initialized(ge, g, m) → (genv_globals_initialized(ge, genv_add_global(g, (id, gd)), m') && genv_next(genv_add_global(g, (id, gd))) == mem_nextblock(m'))",
    seq([
      gens, @tactics.disch_tac, @tactics.disch_then(step => seq([
        rw([initialized, find, add, thm("ptree_gsspec"), @pair.thm("SND"), mp("genv_alloc_global_nextblock", step)]),
        asm_rw([]), @tactics.disch_tac, gens, @class.cond_cases_tac,
        asm_rw([@ind_types.injectivity("option")]), @tactics.disch_tac,
        @tactics.assume_tac(@simp.rewrite_rule(ths([@pair.thm("SND")]))(@drule.match_mp(new_block)(step))), subst_vars(),
        @tactics.first(@list.List([
          @tactics.first_assum(h => @tactics.match_accept_tac(h)),
          seq([
            genv_apply(keep_block), @tactics.exists_tac(tm("(m : Mem)")),
            meson([
              @bool.ispec(tm(unc), mp("genv_alloc_global_unchanged", step)),
              thm("genv_defs_range"), thm("mem_valid_block"),
            ]),
          ]),
        ])),
      ])),
    ]),
  )
  let all = lemma(
    "genv_alloc_globals_initialized",
    ge + "∀ gl : List[\{glob}], " + env + mems + "genv_alloc_globals(ge, m, gl) == SOME(m') → genv_next(g) == mem_nextblock(m) → genv_globals_initialized(ge, g, m) → genv_globals_initialized(ge, genv_add_globals(g, gl), m')",
    seq([
      rw([thm("genv_add_globals")]), @tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
        seq([rw([thm("genv_alloc_globals"), thm("fold_left"), @ind_types.injectivity("option")]), strip(), subst_vars(), asm_rw([])]),
        seq([
          gens, rw([thm("genv_alloc_globals"), thm("fold_left")]),
          @tactics.strip_assume_tac(@bool.ispec(tm("(h : \{glob})"), @pair.thm("PAIR_SURJECTIVE"))),
          asm_rw([]), genv_init_cases("genv_alloc_global", @ind_types.cases("option")), asm_rw([@ind_types.distinctness("option")]),
          @tactics.disch_then(tail => genv_result("genv_alloc_global", step => seq([
            @tactics.disch_tac, @tactics.disch_tac,
            have("genv_globals_initialized((ge : Genv[F, V]), genv_add_global((g : Genv[F, V]), ((x : Positive), (y : Globdef[F, V]))), (a : Mem)) && genv_next(genv_add_global(g, (x, y))) == mem_nextblock(a)",
              meson([step, alloc_step])),
            @tactics.first_assum(ih => genv_apply(@drule.match_mp(ih)(tail))), asm_rw([]), meson([]),
          ]))),
        ]),
      ])),
    ]),
  )
  let gen = lemma(
    "genv_init_mem_characterization_gen",
    "∀ p : Program[F, V], ∀ m : Mem, genv_init_mem(p) == SOME(m) → genv_globals_initialized(genv_globalenv(p), genv_globalenv(p), m)",
    seq([
      gens, rw([thm("genv_init_mem")]),
      @tactics.disch_then(h => seq([
        @tactics.mp_tac(@bool.ispec(tm("(genv_empty_genv(prog_public((p : Program[F, V]))) : Genv[F, V])"), @drule.match_mp(all)(h))),
        @simp.once_rewrite_tac(ths([thm("genv_globalenv")])),
        rw([thm("genv_empty_genv_fields"), thm("mem_nextblock_empty"), initialized, find, thm("ptree_gempty"), @ind_types.distinctness("option")]),
      ])),
    ]),
  )
  let envp = "genv_globalenv(p)"
  let sz = "init_data_list_size(gvar_init(gv))"
  let reading = "(!gvar_volatile(gv) → genv_load_store_init_data(\{envp}, m, b, \{z0}, gvar_init(gv))) && (!gvar_volatile(gv) → mem_loadbytes(m, b, \{z0}, \{sz}) == SOME(genv_bytes_of_init_data_list(\{envp}, gvar_init(gv))))"
  let project = (shape : String) => seq([
    gens, rw([thm(shape)]), @tactics.disch_then(found => @tactics.disch_then(h => seq([
      @tactics.mp_tac(@drule.match_mp(
        @simp.rewrite_rule(ths([initialized]))(@drule.match_mp(gen)(h)),
      )(found)),
      rw([]),
    ]))),
  ])
  let _ = lemma(
    "genv_init_mem_characterization",
    "∀ p : Program[F, V], ∀ b : Positive, ∀ gv : Globvar[V], ∀ m : Mem, genv_find_var_info(\{envp}, b) == SOME(gv) → genv_init_mem(p) == SOME(m) → (mem_range_perm(m, b, \{z0}, \{sz}, Cur, genv_perm_globvar(gv)) && (∀ ofs : Int, ∀ k : Perm_kind, ∀ prm : Permission, mem_perm(m, b, ofs, k, prm) → \{z0} <= ofs && ofs < \{sz} && perm_order(genv_perm_globvar(gv), prm)) && \{reading})",
    project("genv_find_var_info_iff"),
  )
  let _ = lemma(
    "genv_init_mem_characterization_2",
    "∀ p : Program[F, V], ∀ b : Positive, ∀ fd : F, ∀ m : Mem, genv_find_funct_ptr(\{envp}, b) == SOME(fd) → genv_init_mem(p) == SOME(m) → (mem_perm(m, b, \{z0}, Cur, Nonempty) && (∀ ofs : Int, ∀ k : Perm_kind, ∀ prm : Permission, mem_perm(m, b, ofs, k, prm) → ofs == \{z0} && prm == Nonempty))",
    project("genv_find_funct_ptr_iff"),
  )
}

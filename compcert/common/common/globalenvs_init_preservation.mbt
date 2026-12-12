// CompCert's common/Globalenvs.v (v3.18), permission and unchanged_on
// properties. genv_store_zeros_nat_unchanged follows the existing
// natural-number representation of store_zeros. genv_alloc_steps
// retains the result equations disassembled by Coq's destruct steps.

///|
/// Dissect a successful allocation, retaining each intermediate result.
fn genv_alloc_steps() -> @tactics.Tactic raise {
  let opt = @ind_types.cases("option")
  let dist = @ind_types.distinctness("option")
  seq([
    rw([thm("genv_alloc_global")]),
    @tactics.first(@list.List([
      genv_init_cases("SND", @ind_types.cases("globdef")),
      @tactics.struct_cases_tac(@bool.ispec(tm("(g : Globdef[F, V])"), @ind_types.cases("globdef"))),
    ])), asm_rw([]),
    genv_init_cases("mem_alloc", @pair.thm("PAIR_SURJECTIVE")), asm_rw([]),
    @tactics.try_tac(seq([
      genv_init_cases("store_zeros", opt), asm_rw([dist]),
      genv_init_cases("genv_store_init_data_list", opt), asm_rw([dist]),
    ])),
  ])
}

///|
/// Select the result equation of a step by the operation on its left.
fn genv_result(op : String, apply : @tactics.ThmTactic) -> @tactics.Tactic {
  goal => {
    for entry in goal.0 {
      let h = entry.1
      let (lhs, _) = @kernel.dest_eq(@kernel.concl(h)) catch { _ => continue }
      let (head, _) = @basics.strip_comb(lhs)
      if @kernel.is_const(head) && @kernel.dest_const(head).0 == op {
        return apply(h)(goal)
      }
    }
    raise Failure("expected result of " + op)
  }
}

///|
fn prove_genv_init_preservation() -> Unit raise {
  let ge = "∀ ge : Genv[F, V], "
  let glob = "(Positive, Globdef[F, V])"
  let loc = "∀ m : Mem, ∀ b : Positive, ∀ p : Int, "
  let pred = "∀ pred : (Positive, Int) -> Bool, "
  let mems = "∀ m : Mem, ∀ m' : Mem, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let opt = @ind_types.cases("option")
  let dist = @ind_types.distinctness("option")
  let inj = @ind_types.injectivity("option")
  let perm = "∀ k : Perm_kind, ∀ prm : Permission, ∀ b' : Positive, ∀ q : Int, "
  let preserved = "mem_valid_block(m, b') → (mem_perm(m, b', q, k, prm) == mem_perm(m', b', q, k, prm))"
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let _ = lemma(
    "genv_alloc_global_perm",
    ge + perm + "∀ idg : \{glob}, " + mems + "genv_alloc_global(ge, m, idg) == SOME(m') → " + preserved,
    seq([
      gens, genv_alloc_steps(),
      @tactics.disch_then(drop => genv_result("mem_alloc", alloc => seq([
        @tactics.disch_tac,
        have("!mem_valid_block((m : Mem), (y : Positive))", @tactics.accept_tac(mp("mem_fresh_block_alloc", alloc))),
        have("!((b' : Positive) == (y : Positive))", meson([thm("mem_valid_not_valid_diff")])),
        @tactics.try_tac(genv_result("store_zeros", zeros =>
          genv_result("genv_store_init_data_list", stores => seq([
            @tactics.assume_tac(mp("genv_store_zeros_perm", zeros)),
            @tactics.assume_tac(mp("genv_store_init_data_list_perm", stores)),
          ])))),
        meson([mp("mem_perm_alloc_1", alloc), mp("mem_perm_alloc_4", alloc), mp("mem_perm_drop_3", drop), mp("mem_perm_drop_4", drop)]),
      ]))),
    ]),
  )
  let allocs = thm("genv_alloc_globals")
  let list_intro = seq([
    gens, rw([allocs]), genv_init_cases("genv_alloc_global", opt), asm_rw([dist]),
  ])
  let base = (rule : @kernel.Thm, refl : Array[@kernel.Thm]) =>
    seq([rw([rule, inj]), strip(), subst_vars(), rw(refl)])
  let _ = lemma(
    "genv_alloc_globals_perm",
    ge + perm + "∀ gl : List[\{glob}], " + mems + "genv_alloc_globals(ge, m, gl) == SOME(m') → " + preserved,
    seq([@tactics.every(@list.List([@tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac])), @tactics.thenl(@lists.list_induct_tac, @list.List([
      base(allocs, []),
      seq([
        list_intro, @tactics.disch_then(h => @tactics.first_assum(ih => @tactics.assume_tac(@drule.match_mp(ih)(h)))),
        genv_result("genv_alloc_global", h => seq([
          @tactics.disch_tac,
          have("mem_valid_block((a : Mem), (b' : Positive))", seq([
            rw([thm("mem_valid_block"), mp("genv_alloc_global_nextblock", h)]),
            meson([thm("mem_valid_block"), thm("Plt_trans_succ")]),
          ])),
          meson([mp("genv_alloc_global_perm", h)]),
        ])),
      ]),
    ]))]),
  )
  let unc = "mem_unchanged_on(pred, m, m')"
  let refl = thm("mem_unchanged_on_refl")
  let trans = thm("mem_unchanged_on_trans")
  let size = thm("init_data_size")
  let store = thm("genv_store_init_data")
  let stores = thm("genv_store_init_data_list")
  let z1 = "int_of_num(1)"
  let z0 = "int_of_num(0)"
  let suc = @equal.gsym(@int.thm("INT_OF_NUM_SUC"))
  let skip = (len : String) => "(∀ ofs : Int, p <= ofs && ofs < p + \{len} → !pred(b, ofs))"
  let zeros_nat = thm("store_zeros_nat")
  let zero_nat = lemma(
    "genv_store_zeros_nat_unchanged",
    pred + "∀ n : Num, " + loc + "∀ m' : Mem, store_zeros_nat(n, m, b, p) == SOME(m') → \{skip("int_of_num(n)")} → \{unc}",
    seq([@tactics.gen_tac, @tactics.thenl(@nums.induct_tac, @list.List([
      base(zeros_nat, [refl]),
      seq([
        gens, rw([zeros_nat, suc]), genv_init_cases("mem_store", opt), asm_rw([dist]),
        @tactics.disch_then(h => @tactics.first_assum(ih => @tactics.assume_tac(@drule.match_mp(ih)(h)))),
        @tactics.disch_tac,
        genv_result("mem_store", h => seq([
          @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(trans)), @tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.concl(h)))),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([
              @tactics.match_mp_tac(mp("mem_store_unchanged_on", h)), rw([thm("size_chunk")]),
              meson([int_arith_rule("∀ p : Int, ∀ x : Int, ∀ n : Num, p <= x && x < p + \{z1} → p <= x && x < p + (int_of_num(n) + \{z1})")]),
            ]),
            meson([int_arith_rule("∀ p : Int, ∀ x : Int, ∀ n : Num, p + \{z1} <= x && x < p + \{z1} + int_of_num(n) → p <= x && x < p + (int_of_num(n) + \{z1})")]),
          ])),
        ])),
      ]),
    ]))]),
  )
  let zeros = lemma(
    "genv_store_zeros_unchanged",
    pred + loc + "∀ n : Int, ∀ m' : Mem, store_zeros(m, b, p, n) == SOME(m') → \{skip("n")} → \{unc}",
    seq([
      gens, @tactics.thenl(@class.asm_cases_tac(tm("(n : Int) <= \{z0}")), @list.List([
        seq([asm_simp([thm("store_zeros"), thm("Z_to_nat_neg"), zeros_nat, inj]), strip(), subst_vars(), rw([refl])]),
        seq([
          have("\{z0} <= (n : Int)", asm_int_arith()), rw([thm("store_zeros")]),
          @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(zero_nat)(h))),
          asm_simp([thm("Z2Nat_id")]),
        ]),
      ])),
    ]),
  )
  let datum = lemma(
    "genv_store_init_data_unchanged",
    ge + pred + "∀ b : Positive, ∀ i : Init_data, ∀ m : Mem, ∀ p : Int, ∀ m' : Mem, genv_store_init_data(ge, m, b, p, i) == SOME(m') → \{skip("init_data_size(i)")} → \{unc}",
    seq([
      gens, @tactics.struct_cases_tac(@bool.ispec(tm("(i : Init_data)"), @ind_types.cases("init_data"))),
      rw([store, size, inj]),
      @tactics.try_tac(seq([genv_init_cases("genv_find_symbol", opt), asm_rw([dist])])),
      @tactics.first(@list.List([
        seq([@tactics.disch_then(h => @tactics.match_accept_tac(@simp.rewrite_rule(ths([thm("size_chunk"), thm("size_chunk_Mptr")]))(mp("mem_store_unchanged_on", h))))]),
        seq([strip(), subst_vars(), rw([refl])]),
      ])),
    ]),
  )
  let many = lemma(
    "genv_store_init_data_list_unchanged",
    ge + pred + "∀ b : Positive, ∀ il : List[Init_data], ∀ m : Mem, ∀ p : Int, ∀ m' : Mem, genv_store_init_data_list(ge, m, b, p, il) == SOME(m') → (∀ ofs : Int, p <= ofs → !pred(b, ofs)) → \{unc}",
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
      base(stores, [refl]),
      seq([
        gens, rw([stores]), genv_init_cases("genv_store_init_data", opt), asm_rw([dist]),
        @tactics.disch_then(h => @tactics.first_assum(ih => @tactics.assume_tac(@drule.match_mp(ih)(h)))),
        @tactics.disch_tac,
        genv_result("genv_store_init_data", h => seq([
          @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(trans)), @tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.concl(h)))),
          meson([@drule.match_mp(datum)(h), thm("init_data_size_pos"), @int.thm("INT_GE"),
            int_arith_rule("∀ p : Int, ∀ ofs : Int, ∀ n : Int, \{z0} <= n → p + n <= ofs → p <= ofs")]),
        ])),
      ]),
    ]))]),
  )
  let different = "((b0 : Positive) => (ofs : Int) => !(b0 == (y : Positive)))"
  let single = lemma(
    "genv_alloc_global_unchanged",
    ge + pred + "∀ m : Mem, ∀ id : Positive, ∀ g : Globdef[F, V], ∀ m' : Mem, genv_alloc_global(ge, m, (id, g)) == SOME(m') → \{unc}",
    seq([
      gens, genv_alloc_steps(),
      @tactics.disch_then(drop => genv_result("mem_alloc", alloc => seq([
        @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(thm("mem_unchanged_on_implies"))),
        @tactics.exists_tac(tm(different)),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(trans)), @tactics.exists_tac(@pair.dest_pair(@kernel.rand(@kernel.concl(alloc))).0),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              @tactics.match_accept_tac(mp("mem_alloc_unchanged_on", alloc)),
              @tactics.first(@list.List([
                seq([@tactics.match_mp_tac(mp("mem_drop_perm_unchanged_on", drop)), rw([])]),
                genv_result("store_zeros", z => genv_result("genv_store_init_data_list", s => seq([
                  @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(trans)), @tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.concl(z)))),
                  @tactics.thenl(@tactics.conj_tac, @list.List([
                    seq([@tactics.match_mp_tac(@drule.match_mp(zeros)(z)), rw([])]),
                    seq([
                      @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(trans)), @tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.concl(s)))),
                      @tactics.thenl(@tactics.conj_tac, @list.List([
                        seq([@tactics.match_mp_tac(@drule.match_mp(many)(s)), rw([])]),
                        seq([@tactics.match_mp_tac(mp("mem_drop_perm_unchanged_on", drop)), rw([])]),
                      ])),
                    ]),
                  ])),
                ]))),
              ])),
            ])),
          ]),
          meson([mp("mem_fresh_block_alloc", alloc), thm("mem_valid_not_valid_diff")]),
        ])),
      ]))),
    ]),
  )
  let _ = lemma(
    "genv_alloc_globals_unchanged",
    ge + pred + "∀ gl : List[\{glob}], " + mems + "genv_alloc_globals(ge, m, gl) == SOME(m') → \{unc}",
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
      base(allocs, [refl]),
      seq([
        gens, @tactics.struct_cases_tac(@bool.ispec(tm("(h : \{glob})"), @pair.thm("PAIR_SURJECTIVE"))),
        rw([allocs]), genv_init_cases("genv_alloc_global", opt), asm_rw([dist]),
        @tactics.disch_then(h => @tactics.first_assum(ih => @tactics.assume_tac(@drule.match_mp(ih)(h)))),
        meson([single, trans]),
      ]),
    ]))]),
  )
}

///|
/// Apply a rule whose premises are written as successive implications.
fn genv_apply(rule : @kernel.Thm) -> @tactics.Tactic raise {
  @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(rule))
}

///|
/// Run an alternative only if it proves the complete current goal.
fn genv_close(tactic : @tactics.Tactic) -> @tactics.Tactic {
  goal => {
    let result = tactic(goal)
    guard result.1.is_empty() else { raise Failure("initialization proof left a subgoal") }
    result
  }
}

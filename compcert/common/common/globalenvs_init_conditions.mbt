// CompCert's common/Globalenvs.v (v3.18), INITMEM_INVERSION and
// INITMEM_EXISTS. The alignment Fixpoint is Boolean. The Memory
// operations guard directly on the HOL range and access predicates.
// genv_store_zeros_nat_exists follows the natural-number recursion.
// genv_alloc_global_var_inversion exposes the variable allocation case.
// genv_alloc_globals_inversion and genv_alloc_globals_exists name the
// inductions on definitions used by init_mem_inversion and init_mem_exists.

///|
fn define_genv_init_conditions() -> Unit raise {
  let _ = def(
    "genv_init_data_alignment",
    "∀ i : Init_data, genv_init_data_alignment(i) == (match i { Init_int8(n) => int_of_num(1); Init_int16(n) => int_of_num(2); Init_int32(n) => int_of_num(4); Init_int64(n) => archi_align_int64; Init_float32(n) => int_of_num(4); Init_float64(n) => archi_align_float64; Init_addrof(id, ofs) => (if archi_ptr64 { int_of_num(8) } else { int_of_num(4) }); Init_space(n) => int_of_num(1) })",
  )
  let aligned = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
    tm("(genv_init_data_list_aligned : (Int, List[Init_data]) -> Bool)(p, NIL) == T && genv_init_data_list_aligned(p, CONS(i, il)) == (divides(genv_init_data_alignment(i), p) && genv_init_data_list_aligned(p + init_data_size(i), il))"),
  )
  record("genv_init_data_list_aligned", aligned, kind="definition")
}

///|
fn prove_genv_init_conditions() -> Unit raise {
  let ge = "∀ ge : Genv[F, V], "
  let loc = "∀ m : Mem, ∀ b : Positive, ∀ p : Int, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let opt = @ind_types.cases("option")
  let dist = @ind_types.distinctness("option")
  let store = thm("genv_store_init_data")
  let stores = thm("genv_store_init_data_list")
  let alignment = thm("genv_init_data_alignment")
  let aligned = thm("genv_init_data_list_aligned")
  let divides_one = @int.integer_rule(tm("∀ p : Int, divides(int_of_num(1), p)"))
  let cases_i = @tactics.struct_cases_tac(@bool.ispec(tm("(i : Init_data)"), @ind_types.cases("init_data")))
  let aligned_one = lemma(
    "genv_store_init_data_aligned",
    ge + loc + "∀ i : Init_data, ∀ m' : Mem, genv_store_init_data(ge, m, b, p, i) == SOME(m') → divides(genv_init_data_alignment(i), p)",
    seq([
      gens, cases_i, rw([store, alignment, divides_one]),
      @tactics.try_tac(seq([genv_init_cases("genv_find_symbol", opt), asm_rw([dist])])),
      @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(thm("mem_store_valid_access_3"))(h))),
      rw([thm("mem_valid_access"), thm("align_chunk"), thm("align_chunk_Mptr")]), meson([]),
    ]),
  )
  let list_intro = seq([
    gens, rw([stores]), genv_init_cases("genv_store_init_data", opt), asm_rw([dist]),
  ])
  let _ = lemma(
    "genv_store_init_data_list_aligned",
    ge + "∀ b : Positive, ∀ il : List[Init_data], ∀ m : Mem, ∀ p : Int, ∀ m' : Mem, genv_store_init_data_list(ge, m, b, p, il) == SOME(m') → genv_init_data_list_aligned(p, il)",
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
      rw([aligned]), seq([list_intro, rw([aligned]), strip(), meson([aligned_one])]),
    ]))]),
  )
  let _ = lemma(
    "genv_store_init_data_list_free_idents",
    ge + "∀ b : Positive, ∀ i : Positive, ∀ o : Word[64], ∀ il : List[Init_data], ∀ m : Mem, ∀ p : Int, ∀ m' : Mem, genv_store_init_data_list(ge, m, b, p, il) == SOME(m') → MEM(Init_addrof(i, o), il) → (∃ b' : Positive, genv_find_symbol(ge, i) == SOME(b'))",
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        rw([@lists.thm("MEM")]),
        seq([
          list_intro, rw([@lists.thm("MEM")]), strip(),
          @tactics.first(@list.List([
            seq([
              subst_vars(),
              genv_result("genv_store_init_data", h => @tactics.mp_tac(@simp.rewrite_rule(ths([store]))(h))),
              genv_init_cases("genv_find_symbol", opt), asm_rw([dist]), meson([]),
            ]),
            meson([]),
          ])),
        ]),
      ])),
    ]),
  )
}

///|
fn prove_genv_init_exists() -> Unit raise {
  let ge = "∀ ge : Genv[F, V], "
  let loc = "∀ m : Mem, ∀ b : Positive, ∀ p : Int, "
  let globals = "∀ gl : List[(Positive, Globdef[F, V])], "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let zero = "int_of_num(0)"
  let one = "int_of_num(1)"
  let divides_one = @int.integer_rule(tm("∀ p : Int, divides(int_of_num(1), p)"))
  let size = thm("init_data_size")
  let list_size = thm("init_data_list_size")
  let align = thm("genv_init_data_alignment")
  let aligned = thm("genv_init_data_list_aligned")
  let store = thm("genv_store_init_data")
  let stores = thm("genv_store_init_data_list")
  let alloc = thm("genv_alloc_global")
  let allocs = thm("genv_alloc_globals")
  let range = thm("mem_range_perm")
  let access_store = thm("mem_valid_access_store")
  let access = thm("mem_valid_access")
  let valid_store = @simp.rewrite_rule(ths([access]))(access_store)
  let witness_mem = seq([@tactics.exists_tac(tm("(m : Mem)")), rw([])])
  let storeperm = thm("genv_store_init_data_perm")
  let writable = "Cur, Writable"
  let resolved = (env : String, il : String) =>
    "(∀ id : Positive, ∀ ofs : Word[64], MEM(Init_addrof(id, ofs), \{il}) → (∃ b : Positive, genv_find_symbol(\{env}, id) == SOME(b)))"
  let conditions = (env : String, v : String) =>
    "(genv_init_data_list_aligned(\{zero}, gvar_init(\{v})) && \{resolved(env, "gvar_init(" + v + ")")})"
  let zeros_nat = thm("store_zeros_nat")
  let suc = @equal.gsym(@int.thm("INT_OF_NUM_SUC"))
  let zeros_exists_nat = lemma(
    "genv_store_zeros_nat_exists",
    "∀ n : Num, " + loc + "mem_range_perm(m, b, p, p + int_of_num(n), \{writable}) → (∃ m' : Mem, store_zeros_nat(n, m, b, p) == SOME(m'))",
    @tactics.thenl(@nums.induct_tac, @list.List([
      seq([rw([zeros_nat]), strip(), witness_mem]),
      seq([
        gens, rw([zeros_nat, suc]), @tactics.disch_tac,
        have("∃ m1 : Mem, mem_store(Mint8unsigned, (m : Mem), (b : Positive), (p : Int), vzero) == SOME(m1)", seq([
          @tactics.match_mp_tac(valid_store), rw([thm("align_chunk"), divides_one, thm("size_chunk"), range]),
          meson([range, int_arith_rule("∀ p : Int, ∀ x : Int, ∀ n : Num, p <= x && x < p + \{one} → p <= x && x < p + (int_of_num(n) + \{one})")]),
        ])),
        @tactics.pop_assum(@tactics.strip_assume_tac), asm_rw([]),
        @tactics.first_assum(ih => @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(ih))), rw([range]),
        meson([range, thm("mem_perm_store_1"), int_arith_rule("∀ p : Int, ∀ x : Int, ∀ n : Num, p + \{one} <= x && x < p + \{one} + int_of_num(n) → p <= x && x < p + (int_of_num(n) + \{one})")]),
      ]),
    ])),
  )
  let zeros_exists = lemma(
    "genv_store_zeros_exists",
    loc + "∀ n : Int, mem_range_perm(m, b, p, p + n, \{writable}) → (∃ m' : Mem, store_zeros(m, b, p, n) == SOME(m'))",
    seq([
      gens, @tactics.thenl(@class.asm_cases_tac(tm("(n : Int) <= \{zero}")), @list.List([
        seq([asm_simp([thm("store_zeros"), thm("Z_to_nat_neg"), zeros_nat]), @tactics.disch_tac, witness_mem]),
        seq([
          have("\{zero} <= (n : Int)", asm_int_arith()), rw([thm("store_zeros")]),
          @tactics.disch_tac, @tactics.match_mp_tac(zeros_exists_nat), asm_simp([thm("Z2Nat_id")]),
        ]),
      ])),
    ]),
  )
  let exists_one = lemma(
    "genv_store_init_data_exists",
    ge + loc + "∀ i : Init_data, mem_range_perm(m, b, p, p + init_data_size(i), \{writable}) → divides(genv_init_data_alignment(i), p) → (∀ id : Positive, ∀ ofs : Word[64], i == Init_addrof(id, ofs) → (∃ b' : Positive, genv_find_symbol(ge, id) == SOME(b'))) → (∃ m' : Mem, genv_store_init_data(ge, m, b, p, i) == SOME(m'))",
    seq([
      gens,
      @tactics.struct_cases_tac(@bool.ispec(tm("(i : Init_data)"), @ind_types.cases("init_data"))),
      rw([store, size, align, @theorems.thm("UNWIND_THM1")] ), strip(),
      @tactics.try_tac(seq([
        genv_init_cases("genv_find_symbol", @ind_types.cases("option")), asm_rw([]),
      ])),
      @tactics.first(@list.List([
        seq([@tactics.match_mp_tac(valid_store),
          asm_rw([thm("size_chunk"), thm("align_chunk"), thm("size_chunk_Mptr"), thm("align_chunk_Mptr")])]),
        genv_close(witness_mem),
        meson([@ind_types.distinctness("option"), @equal.gsym(@ind_types.distinctness("option"))]),
      ])),
    ]),
  )
  let subrange = (head : Bool) => if head {
    int_arith_rule("∀ p : Int, ∀ h : Int, ∀ t : Int, ∀ x : Int, \{zero} <= t → p <= x && x < p + h → p <= x && x < p + (h + t)")
  } else {
    int_arith_rule("∀ p : Int, ∀ h : Int, ∀ t : Int, ∀ x : Int, \{zero} <= h → p + h <= x && x < p + h + t → p <= x && x < p + (h + t)")
  }
  let exists_list = lemma(
    "genv_store_init_data_list_exists",
    ge + "∀ b : Positive, ∀ il : List[Init_data], ∀ m : Mem, ∀ p : Int, mem_range_perm(m, b, p, p + init_data_list_size(il), \{writable}) → genv_init_data_list_aligned(p, il) → \{resolved("ge", "il")} → (∃ m' : Mem, genv_store_init_data_list(ge, m, b, p, il) == SOME(m'))",
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
      seq([rw([stores]), strip(), witness_mem]),
      seq([
        gens, rw([stores, aligned, list_size, @lists.thm("MEM")]), strip(),
        have("∃ m1 : Mem, genv_store_init_data((ge : Genv[F, V]), (m : Mem), (b : Positive), (p : Int), (h : Init_data)) == SOME(m1)",
          seq([
            @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(exists_one)), rw([range]),
            meson([range, thm("init_data_list_size_pos"), @int.thm("INT_GE"), subrange(true)]),
          ])),
        @tactics.pop_assum(@tactics.strip_assume_tac), asm_rw([]),
        @tactics.first_assum(ih => @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(ih))), rw([range]),
        meson([range, storeperm, thm("init_data_size_pos"), @int.thm("INT_GE"), subrange(false)]),
      ]),
    ]))]),
  )
  let fresh_range = (sz : String) => "mem_range_perm((x : Mem), (y : Positive), \{zero}, \{sz}, Cur, Freeable)"
  let sz = "init_data_list_size(gvar_init((a : Globvar[V])))"
  let allocate = (len : String) => seq([
    asm_rw([alloc, @pair.thm("SND")]),
    genv_init_cases("mem_alloc", @pair.thm("PAIR_SURJECTIVE")), asm_rw([]),
    have(fresh_range(len), seq([rw([range]), meson([thm("mem_perm_alloc_2")])])),
  ])
  let weakening = seq([rw([range]), meson([range, thm("mem_perm_implies"), thm("perm_order_rules")])])
  let _ = lemma(
    "genv_alloc_global_exists",
    ge + "∀ m : Mem, ∀ ig : (Positive, Globdef[F, V]), (match SND(ig) { Gfun(f) => T; Gvar(v) => \{conditions("ge", "v")} }) → (∃ m' : Mem, genv_alloc_global(ge, m, ig) == SOME(m'))",
    seq([
      gens,
      @tactics.thenl(@tactics.strip_assume_tac(@bool.ispec(tm("SND((ig : (Positive, Globdef[F, V])))"), @ind_types.cases("globdef"))), @list.List([
        seq([asm_rw([]), allocate(one), @tactics.match_mp_tac(thm("mem_range_perm_drop_2")), asm_rw([])]),
        seq([
          asm_rw([]), @tactics.strip_tac, allocate(sz),
          have("∃ m2 : Mem, store_zeros((x : Mem), (y : Positive), \{zero}, \{sz}) == SOME(m2)", seq([
            @tactics.match_mp_tac(zeros_exists), rw([@int.thm("INT_ADD_LID")]), weakening,
          ])),
          @tactics.pop_assum(@tactics.strip_assume_tac), asm_rw([]),
          have("∃ m3 : Mem, genv_store_init_data_list((ge : Genv[F, V]), (m2 : Mem), (y : Positive), \{zero}, gvar_init((a : Globvar[V]))) == SOME(m3)", seq([
            genv_apply(exists_list), asm_rw([@int.thm("INT_ADD_LID")]), rw([range]),
            meson([range, thm("genv_store_zeros_perm"), thm("mem_perm_implies"), thm("perm_order_rules")]),
          ])),
          @tactics.pop_assum(@tactics.strip_assume_tac), asm_rw([]),
          @tactics.match_mp_tac(thm("mem_range_perm_drop_2")), rw([range]),
          meson([range, thm("genv_store_zeros_perm"), thm("genv_store_init_data_list_perm")]),
        ]),
      ])),
    ]),
  )
  let all_conditions = (env : String, defs : String) =>
    "(∀ id : Positive, ∀ v : Globvar[V], MEM((id, Gvar(v)), \{defs}) → \{conditions(env, "v")})"
  let all = lemma(
    "genv_alloc_globals_exists",
    ge + globals + "∀ m : Mem, \{all_conditions("ge", "gl")} → (∃ m' : Mem, genv_alloc_globals(ge, m, gl) == SOME(m'))",
    seq([@tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
      seq([rw([allocs]), strip(), witness_mem]),
      seq([
        gens, rw([allocs, @lists.thm("MEM")]), @tactics.disch_tac,
        have("∃ m1 : Mem, genv_alloc_global((ge : Genv[F, V]), (m : Mem), (h : (Positive, Globdef[F, V]))) == SOME(m1)", seq([
          @tactics.match_mp_tac(thm("genv_alloc_global_exists")),
          @tactics.strip_assume_tac(@bool.ispec(tm("(h : (Positive, Globdef[F, V]))"), @pair.thm("PAIR_SURJECTIVE"))),
          asm_rw([@pair.thm("SND")]),
          @tactics.strip_assume_tac(@bool.ispec(tm("(y : Globdef[F, V])"), @ind_types.cases("globdef"))),
          asm_rw([]),
          @tactics.first_assum(h => @tactics.mp_tac(@bool.specl(@list.List([tm("(x : Positive)"), tm("(a : Globvar[V])")]), h))),
          asm_rw([@pair.thm("PAIR_EQ")]),
        ])),
        @tactics.pop_assum(@tactics.strip_assume_tac), asm_rw([]),
        @tactics.first_assum(@tactics.match_mp_tac), meson([]),
      ]),
    ]))]),
  )
  let _ = lemma(
    "genv_init_mem_exists",
    "∀ p : Program[F, V], \{all_conditions("genv_globalenv(p)", "prog_defs(p)")} → (∃ m : Mem, genv_init_mem(p) == SOME(m))",
    seq([rw([thm("genv_init_mem")]), meson([all])]),
  )
}

///|
fn prove_genv_init_inversion() -> Unit raise {
  let ge = "∀ ge : Genv[F, V], "
  let glob = "(Positive, Globdef[F, V])"
  let m = "∀ m : Mem, ∀ m' : Mem, "
  let globvar = "∀ id : Positive, ∀ v : Globvar[V], "
  let zero = "int_of_num(0)"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let cond = (env : String) =>
    "(genv_init_data_list_aligned(\{zero}, gvar_init(v)) && (∀ i : Positive, ∀ o : Word[64], MEM(Init_addrof(i, o), gvar_init(v)) → (∃ b : Positive, genv_find_symbol(\{env}, i) == SOME(b))))"
  let opt = @ind_types.cases("option")
  let dist = @ind_types.distinctness("option")
  let from_store = (rule : String, h : @kernel.Thm) => @drule.match_mp(thm(rule))(h)
  let one = lemma(
    "genv_alloc_global_var_inversion",
    ge + m + globvar + "genv_alloc_global(ge, m, (id, Gvar(v))) == SOME(m') → " + cond("ge"),
    seq([
      gens, rw([thm("genv_alloc_global"), @pair.thm("SND")]),
      genv_init_cases("mem_alloc", @pair.thm("PAIR_SURJECTIVE")), asm_rw([]),
      genv_init_cases("store_zeros", opt), asm_rw([dist]),
      genv_init_cases("genv_store_init_data_list", opt), asm_rw([dist]),
      @tactics.disch_tac,
      genv_result("genv_store_init_data_list", h => seq([
        rw([from_store("genv_store_init_data_list_aligned", h)]),
        meson([from_store("genv_store_init_data_list_free_idents", h)]),
      ])),
    ]),
  )
  let all = lemma(
    "genv_alloc_globals_inversion",
    ge + "∀ gl : List[\{glob}], " + m + globvar +
      "genv_alloc_globals(ge, m, gl) == SOME(m') → MEM((id, Gvar(v)), gl) → " + cond("ge"),
    seq([@tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
      rw([@lists.thm("MEM")]),
      seq([
        gens, rw([thm("genv_alloc_globals"), @lists.thm("MEM")]),
        genv_init_cases("genv_alloc_global", opt), asm_rw([dist]),
        strip(), subst_vars(), meson([one]),
      ]),
    ]))]),
  )
  let _ = lemma(
    "genv_init_mem_inversion",
    "∀ p : Program[F, V], ∀ m : Mem, " + globvar +
      "genv_init_mem(p) == SOME(m) → MEM((id, Gvar(v)), prog_defs(p)) → " + cond("genv_globalenv(p)"),
    seq([rw([thm("genv_init_mem")]), meson([all])]),
  )
}

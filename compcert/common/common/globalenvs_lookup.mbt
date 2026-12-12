// CompCert's common/Globalenvs.v (v3.18), properties of Genv lookups.
// genv_invert_symbol uses the original PTree fold. Its two list lemmas
// factor the fold argument through ptree_fold_spec and the membership
// characterization of ptree_elements. The 32-bit shift corollary has a
// false premise for this port's RISC-V 64-bit target.

///|
let invert_step : String = "((acc : Option[Positive]) => (id : Positive) => (b' : Positive) => (if b == b' { SOME(id) } else { acc }))"

///|
fn define_genv_lookup() -> Unit raise {
  let _ = def(
    "genv_invert_symbol",
    "∀ ge : Genv[F, V], ∀ b : Positive, genv_invert_symbol(ge, b) == ptree_fold(\{invert_step}, genv_symb(ge), NONE)",
  )
  let _ = def(
    "genv_advance_next",
    "∀ gl : List[(Positive, Globdef[F, V])], ∀ x : Positive, genv_advance_next(gl, x) == fold_left((n : Positive) => (ig : (Positive, Globdef[F, V])) => pos_succ(n), gl, x)",
  )
}

///|
fn prove_genv_lookup() -> Unit raise {
  let ge = "∀ ge : Genv[F, V], "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let opt_inj = @ind_types.injectivity("option")
  let opt_dist = @ind_types.distinctness("option")
  let gd_inj = @ind_types.injectivity("globdef")
  let gd_dist = @ind_types.distinctness("globdef")
  let cases_on = (v : String, name : String) =>
    @tactics.struct_cases_tac(@bool.ispec(tm(v), @ind_types.cases(name)))
  let lookup = thm("genv_find_symbol")
  let _ = lemma(
    "genv_public_symbol_exists",
    ge + "∀ id : Positive, genv_public_symbol(ge, id) → (∃ b : Positive, genv_find_symbol(ge, id) == SOME(b))",
    seq([gens, rw([thm("genv_public_symbol")]), cases_on("genv_find_symbol((ge : Genv[F, V]), id)", "option"), rw([]), meson([])]),
  )
  let shift = (facts : Array[@kernel.Thm]) => seq([
    gens, rw([thm("genv_symbol_address")]),
    cases_on("genv_find_symbol((ge : Genv[F, V]), id)", "option"), rw(facts),
  ])
  let _ = lemma(
    "genv_shift_symbol_address",
    ge + "∀ id : Positive, ∀ ofs : Word[64], ∀ delta : Word[64], genv_symbol_address(ge, id, integers_add(ofs, delta)) == val_offset_ptr(genv_symbol_address(ge, id, ofs), delta)",
    shift([thm("val_offset_ptr")]),
  )
  let _ = lemma(
    "genv_shift_symbol_address_64",
    ge + "∀ id : Positive, ∀ ofs : Word[64], ∀ n : Word[64], archi_ptr64 → genv_symbol_address(ge, id, integers_add(ofs, ptrofs_of_int64(n))) == val_addl(genv_symbol_address(ge, id, ofs), Vlong(n))",
    shift([thm("val_addl"), thm("archi_ptr64")]),
  )
  let fptr = thm("genv_find_funct_ptr")
  let findfun = thm("genv_find_funct")
  let _ = lemma(
    "genv_find_funct_find_funct_ptr",
    ge + "∀ b : Positive, genv_find_funct(ge, Vptr(b, integers_zero)) == genv_find_funct_ptr(ge, b)",
    rw([findfun]),
  )
  let _ = lemma(
    "genv_find_funct_inv",
    ge + "∀ v : Val, ∀ f : F, genv_find_funct(ge, v) == SOME(f) → (∃ b : Positive, v == Vptr(b, integers_zero))",
    seq([gens, cases_on("(v : Val)", "val"), rw([findfun, opt_dist]), @class.cond_cases_tac, asm_rw([opt_dist]), meson([])]),
  )
  let shape = (op : @kernel.Thm) => seq([
    gens, rw([op]), cases_on("genv_find_def((ge : Genv[F, V]), b)", "option"), rw([opt_dist, opt_inj]),
    cases_on("(a : Globdef[F, V])", "globdef"), rw([opt_dist, opt_inj, gd_dist, @equal.gsym(gd_dist), gd_inj]),
  ])
  let _ = lemma(
    "genv_find_funct_ptr_iff",
    ge + "∀ b : Positive, ∀ f : F, (genv_find_funct_ptr(ge, b) == SOME(f)) == (genv_find_def(ge, b) == SOME(Gfun(f)))",
    shape(fptr),
  )
  let varinfo = lemma(
    "genv_find_var_info_iff",
    ge + "∀ b : Positive, ∀ v : Globvar[V], (genv_find_var_info(ge, b) == SOME(v)) == (genv_find_def(ge, b) == SOME(Gvar(v)))",
    shape(thm("genv_find_var_info")),
  )
  let _ = lemma(
    "genv_global_addresses_distinct",
    ge + "∀ id1 : Positive, ∀ id2 : Positive, ∀ b1 : Positive, ∀ b2 : Positive, !(id1 == id2) → genv_find_symbol(ge, id1) == SOME(b1) → genv_find_symbol(ge, id2) == SOME(b2) → !(b1 == b2)",
    seq([rw([lookup]), meson([thm("genv_vars_inj")])]),
  )
  let inv = thm("genv_invert_symbol")
  let inv_fold = "((acc : Option[Positive]) => (kv : (Positive, Positive)) => (if b == SND(kv) { SOME(FST(kv)) } else { acc }))"
  let kv_cases = @tactics.struct_cases_tac(@bool.ispec(tm("(h : (Positive, Positive))"), @pair.thm("PAIR_SURJECTIVE")))
  let unfold = [thm("fold_left"), @lists.thm("MEM"), @pair.thm("FST"), @pair.thm("SND"), @pair.thm("PAIR_EQ")]
  let found = lemma(
    "genv_invert_symbol_fold_found",
    "∀ l : List[(Positive, Positive)], ∀ b : Positive, ∀ id : Positive, ∀ acc : Option[Positive], fold_left(\{inv_fold}, l, acc) == SOME(id) → acc == SOME(id) || MEM((id, b), l)",
    seq([@lists.list_induct_tac, rw(unfold), gens, kv_cases, rw(unfold), @class.cond_cases_tac,
      @tactics.disch_then(h => @tactics.first_assum(ih => @tactics.mp_tac(@drule.match_mp(ih)(h)))),
      asm_rw([opt_inj]), meson([])]),
  )
  let exists = lemma(
    "genv_invert_symbol_fold_exists",
    "∀ l : List[(Positive, Positive)], ∀ b : Positive, ∀ acc : Option[Positive], (∃ id : Positive, acc == SOME(id) || MEM((id, b), l)) → (∃ id : Positive, fold_left(\{inv_fold}, l, acc) == SOME(id))",
    seq([@lists.list_induct_tac, rw(unfold), gens, kv_cases, rw(unfold), @class.cond_cases_tac,
      @tactics.disch_tac, @tactics.first_assum(@tactics.match_mp_tac), asm_rw([]), meson([])]),
  )
  let sound = lemma(
    "genv_invert_find_symbol",
    ge + "∀ id : Positive, ∀ b : Positive, genv_invert_symbol(ge, b) == SOME(id) → genv_find_symbol(ge, id) == SOME(b)",
    seq([rw([inv, thm("ptree_fold_spec"), lookup]), gens,
      @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(found)(h))), rw([opt_dist]), meson([thm("ptree_elements_complete")])]),
  )
  let _ = lemma(
    "genv_find_invert_symbol",
    ge + "∀ id : Positive, ∀ b : Positive, genv_find_symbol(ge, id) == SOME(b) → genv_invert_symbol(ge, b) == SOME(id)",
    seq([
      strip(), have("∃ id' : Positive, genv_invert_symbol((ge : Genv[F, V]), b) == SOME(id')", seq([
        rw([inv, thm("ptree_fold_spec")]), @tactics.match_mp_tac(exists), @tactics.exists_tac(tm("(id : Positive)")),
        rw([opt_dist]), @tactics.match_mp_tac(thm("ptree_elements_correct")), asm_rw([@equal.gsym(lookup)]),
      ])),
      meson([sound, @simp.rewrite_rule(ths([@equal.gsym(lookup)]))(thm("genv_vars_inj"))]),
    ]),
  )
  let vv = "genv_find_var_info((ge : Genv[F, V]), b)"
  let _ = lemma(
    "genv_block_is_volatile_below",
    ge + "∀ b : Positive, genv_block_is_volatile(ge, b) → plt(b, genv_next(ge))",
    seq([gens, rw([thm("genv_block_is_volatile")]),
      @tactics.strip_assume_tac(@bool.ispec(tm(vv), @ind_types.cases("option"))), asm_rw([]),
      @tactics.first_assum(h => @tactics.assume_tac(@simp.rewrite_rule(ths([varinfo, thm("genv_find_def")]))(h))),
      meson([thm("genv_defs_range")])]),
  )
  let fold = [thm("genv_add_globals"), thm("genv_advance_next"), thm("fold_left"), thm("genv_add_global_fields")]
  let gl = "∀ gl : List[(Positive, Globdef[F, V])], "
  let _ = lemma(
    "genv_next_add_globals", gl + ge + "genv_next(genv_add_globals(ge, gl)) == genv_advance_next(gl, genv_next(ge))",
    seq([rw([thm("genv_add_globals"), thm("genv_advance_next")]), @lists.list_induct_tac, asm_rw(fold)]),
  )
  let pub_gl = lemma(
    "genv_public_add_globals", gl + ge + "genv_public(genv_add_globals(ge, gl)) == genv_public(ge)",
    seq([rw([thm("genv_add_globals")]), @lists.list_induct_tac, asm_rw(fold)]),
  )
  let _ = lemma(
    "genv_globalenv_public",
    "∀ p : Program[F, V], genv_public(genv_globalenv(p)) == prog_public(p)",
    rw([thm("genv_globalenv"), pub_gl, thm("genv_empty_genv_fields")]),
  )
}

///|
/// Globalenvs.v, GLOBALENV_PRINCIPLES and find_symbol_inversion.
fn prove_genv_symbol_inversion() -> Unit raise {
  let ge = "∀ ge : Genv[F, V], "
  let gl = "∀ gl : List[(Positive, Globdef[F, V])], "
  let pred = "∀ pred : (Genv[F, V]) -> Bool, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let pairs = [@pair.thm("FST"), @pair.thm("SND")]
  let fold = [thm("genv_add_globals"), thm("fold_left"), @lists.thm("MEM")]
  let preserve = lemma(
    "genv_add_globals_preserves",
    pred + gl + ge + "(∀ g0 : Genv[F, V], ∀ id : Positive, ∀ g : Globdef[F, V], pred(g0) → MEM((id, g), gl) → pred(genv_add_global(g0, (id, g)))) → pred(ge) → pred(genv_add_globals(ge, gl))",
    seq([
      rw([thm("genv_add_globals")]), @tactics.gen_tac, @lists.list_induct_tac, rw(fold), gens,
      @tactics.struct_cases_tac(@bool.ispec(tm("(h : (Positive, Globdef[F, V]))"), @pair.thm("PAIR_SURJECTIVE"))),
      @tactics.disch_tac, @tactics.disch_tac, meson([]),
    ]),
  )
  let _ = lemma(
    "genv_find_symbol_inversion",
    "∀ p : Program[F, V], ∀ x : Positive, ∀ b : Positive, genv_find_symbol(genv_globalenv(p), x) == SOME(b) → MEM(x, prog_defs_names(p))",
    seq([
      gens, rw([thm("genv_globalenv")]),
      @tactics.mp_tac(@simp.rewrite_rule(ths([]))(@bool.specl(@list.List([
        tm("(g0 : Genv[F, V]) => genv_find_symbol(g0, (x : Positive)) == SOME((b : Positive)) → MEM(x, prog_defs_names((p : Program[F, V])))"),
        tm("prog_defs((p : Program[F, V]))"),
        tm("(genv_empty_genv(prog_public((p : Program[F, V]))) : Genv[F, V])"),
      ]), preserve))),
      have("(∀ g0 : Genv[F, V], ∀ id : Positive, ∀ g : Globdef[F, V], (genv_find_symbol(g0, (x : Positive)) == SOME((b : Positive)) → MEM(x, prog_defs_names((p : Program[F, V])))) → MEM((id, g), prog_defs(p)) → genv_find_symbol(genv_add_global(g0, (id, g)), x) == SOME(b) → MEM(x, prog_defs_names(p)))", seq([
        gens, @tactics.disch_tac, @tactics.disch_tac,
        rw([thm("genv_find_symbol"), thm("genv_add_global_fields"), thm("ptree_gsspec")] + pairs),
        @class.cond_cases_tac, strip(), subst_vars(),
        @tactics.first(@list.List([
          genv_close(seq([
            rw([thm("prog_defs_names"), @lists.thm("MEM_MAP")]),
            @tactics.exists_tac(tm("((id : Positive), (g : Globdef[F, V]))")),
            asm_rw(pairs),
          ])),
          meson([thm("genv_find_symbol")]),
        ])),
      ])),
      @tactics.pop_assum(step => @tactics.disch_then(rule => @tactics.mp_tac(@bool.mp(rule, step)))),
      rw([thm("genv_find_symbol"), thm("genv_empty_genv_fields"), thm("ptree_gempty"), @ind_types.distinctness("option")]),
    ]),
  )
}

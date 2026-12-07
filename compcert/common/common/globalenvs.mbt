// CompCert's common/Globalenvs.v (v3.18), Genv.t, lookup, and
// construction. The record is a subtype of (public, symb, defs, next);
// genv_wf states its two range conditions and injectivity. mkgenv takes
// only the data. genv_mkgenv_fields exposes them for well-formed inputs.
// The coercion from Genv.t to Senv.t is explicit. Genv's fields retain
// their Coq names and module operations carry the genv_ prefix.
//
// Not ported (this list covers all of Globalenvs.v, whose port spans the
// globalenvs*.mbt files):
// - shift_symbol_address_32: it assumes Archi.ptr64 = false, and the port
//   fixes ptr64 to true.
// - The *_transf_partial lemmas (find_funct_ptr_transf_partial,
//   find_funct_transf_partial, find_symbol_transf_partial,
//   senv_transf_partial, init_mem_transf_partial): Renumber is a total
//   transformation, and the total versions are ported.
// - Unused by Renumber's proof:
//   - add_globals: add_globals_preserves, add_globals_ensures,
//     add_globals_unique_preserves, add_globals_unique_ensures,
//     in_norepet_unique, add_globals_norepet_ensures;
//   - lookups: find_symbol_inversion, find_def_inversion,
//     find_funct_ptr_inversion, find_funct_inversion, find_funct_ptr_prop,
//     find_funct_prop, find_symbol_not_fresh, find_def_not_fresh,
//     find_funct_ptr_not_fresh, find_var_info_not_fresh;
//   - the contents of the initial memory: alloc_global_perm,
//     alloc_globals_perm, store_zeros_unchanged, store_init_data_unchanged,
//     store_init_data_list_unchanged, store_zeros_loadbytes,
//     init_data_size_addrof, store_init_data_loadbytes,
//     store_init_data_list_loadbytes, read_as_zero_unchanged,
//     store_zeros_read_as_zero, store_init_data_list_charact,
//     alloc_global_unchanged, alloc_globals_unchanged,
//     load_store_init_data_invariant, alloc_global_initialized,
//     alloc_globals_initialized, init_mem_characterization_gen,
//     init_mem_characterization, init_mem_characterization_2,
//     store_init_data_aligned, store_init_data_list_aligned,
//     store_init_data_list_free_idents, init_mem_inversion;
//   - its neutrality under injections: store_zeros_neutral,
//     store_init_data_neutral, store_init_data_list_neutral,
//     alloc_global_neutral, advance_next_le, alloc_globals_neutral,
//     initmem_inject;
//   - its existence: store_zeros_exists, store_init_data_exists,
//     store_init_data_list_exists, alloc_global_exists, init_mem_exists.

///|
let genv_st : String = "Ptree_tree[Positive]"

///|
let genv_dt : String = "Ptree_tree[Globdef[F, V]]"

///|
fn define_globalenvs() -> Unit raise {
  let rep = "(List[Positive], \{genv_st}, \{genv_dt}, Positive)"
  let wf = def(
    "genv_wf",
    "∀ symb : \{genv_st}, ∀ defs : \{genv_dt}, ∀ n : Positive, genv_wf(symb, defs, n) == ((∀ id : Positive, ∀ b : Positive, ptree_get(id, symb) == SOME(b) → plt(b, n)) && (∀ b : Positive, ∀ g : Globdef[F, V], ptree_get(b, defs) == SOME(g) → plt(b, n)) && (∀ id1 : Positive, ∀ id2 : Positive, ∀ b : Positive, ptree_get(id1, symb) == SOME(b) → ptree_get(id2, symb) == SOME(b) → id1 == id2))",
  )
  let exists = @decl.prove(
    tm("∃ d : \{rep}, genv_wf(FST(SND(d)), FST(SND(SND(d))), SND(SND(SND(d))))"),
    seq([
      @tactics.exists_tac(tm("((NIL, ptree_empty, ptree_empty, XH) : \{rep})")),
      rw([wf, @pair.thm("FST"), @pair.thm("SND"), thm("ptree_empty"), thm("ptree_get"), @ind_types.distinctness("option")]),
    ]),
  )
  record("genv_tybij", @class.new_type_definition("genv", ("mk_genv", "dest_genv"), exists), kind="datatype")
  let _ = def(
    "mkgenv",
    "∀ public : List[Positive], ∀ symb : \{genv_st}, ∀ defs : \{genv_dt}, ∀ n : Positive, mkgenv(public, symb, defs, n) == mk_genv((public, symb, defs, n))",
  )
  let fields = [
    ("genv_public", "FST(dest_genv(ge))"),
    ("genv_symb", "FST(SND(dest_genv(ge)))"),
    ("genv_defs", "FST(SND(SND(dest_genv(ge))))"),
    ("genv_next", "SND(SND(SND(dest_genv(ge))))"),
  ]
  for field in fields {
    let _ = def(field.0, "∀ ge : Genv[F, V], \{field.0}(ge) == \{field.1}")
  }
  let ge = "∀ ge : Genv[F, V], "
  let _ = def("genv_find_symbol", ge + "∀ id : Positive, genv_find_symbol(ge, id) == ptree_get(id, genv_symb(ge))")
  let _ = def("genv_symbol_address", ge + "∀ id : Positive, ∀ ofs : Word[64], genv_symbol_address(ge, id, ofs) == (match genv_find_symbol(ge, id) { SOME(b) => Vptr(b, ofs); NONE => Vundef })")
  let _ = def("genv_public_symbol", ge + "∀ id : Positive, genv_public_symbol(ge, id) == (match genv_find_symbol(ge, id) { SOME(b) => MEM(id, genv_public(ge)); NONE => F })")
  let _ = def("genv_find_def", ge + "∀ b : Positive, genv_find_def(ge, b) == ptree_get(b, genv_defs(ge))")
  let _ = def("genv_find_funct_ptr", ge + "∀ b : Positive, genv_find_funct_ptr(ge, b) == (match genv_find_def(ge, b) { SOME(Gfun(f)) => SOME(f); w => NONE })")
  let _ = def("genv_find_funct", ge + "∀ v : Val, genv_find_funct(ge, v) == (match v { Vptr(b, ofs) => (if ofs == integers_zero { genv_find_funct_ptr(ge, b) } else { NONE }); w => NONE })")
  let _ = def("genv_find_var_info", ge + "∀ b : Positive, genv_find_var_info(ge, b) == (match genv_find_def(ge, b) { SOME(Gvar(v)) => SOME(v); w => NONE })")
  let _ = def("genv_block_is_volatile", ge + "∀ b : Positive, genv_block_is_volatile(ge, b) == (match genv_find_var_info(ge, b) { SOME(gv) => gvar_volatile(gv); NONE => F })")
  let _ = def("genv_add_global", ge + "∀ ig : (Positive, Globdef[F, V]), genv_add_global(ge, ig) == mkgenv(genv_public(ge), ptree_set(FST(ig), genv_next(ge), genv_symb(ge)), ptree_set(genv_next(ge), SND(ig), genv_defs(ge)), pos_succ(genv_next(ge)))")
  let _ = def("genv_add_globals", ge + "∀ gl : List[(Positive, Globdef[F, V])], genv_add_globals(ge, gl) == fold_left(genv_add_global, gl, ge)")
  let _ = def("genv_empty_genv", "∀ public : List[Positive], (genv_empty_genv(public) : Genv[F, V]) == mkgenv(public, ptree_empty, ptree_empty, XH)")
  let _ = def("genv_globalenv", "∀ p : Program[F, V], genv_globalenv(p) == genv_add_globals(genv_empty_genv(prog_public(p)), prog_defs(p))")
}

///|
fn prove_globalenvs() -> Unit raise {
  let tybij = thm("genv_tybij")
  let fields = [thm("genv_public"), thm("genv_symb"), thm("genv_defs"), thm("genv_next")]
  let pairs = [@pair.thm("FST"), @pair.thm("SND")]
  let wf = thm("genv_wf")
  let ge = "∀ ge : Genv[F, V], "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let wf_fields = lemma("genv_wf_fields", ge + "genv_wf(genv_symb(ge), genv_defs(ge), genv_next(ge))", seq([rw(fields), meson([tybij])]))
  let ranges = @decl.rewrite_rule(ths([wf]))(wf_fields)
  let sr = lemma("genv_symb_range", ge + "∀ id : Positive, ∀ b : Positive, ptree_get(id, genv_symb(ge)) == SOME(b) → plt(b, genv_next(ge))", meson([ranges]))
  let dr = lemma("genv_defs_range", ge + "∀ b : Positive, ∀ g : Globdef[F, V], ptree_get(b, genv_defs(ge)) == SOME(g) → plt(b, genv_next(ge))", meson([ranges]))
  let vi = lemma("genv_vars_inj", ge + "∀ id1 : Positive, ∀ id2 : Positive, ∀ b : Positive, ptree_get(id1, genv_symb(ge)) == SOME(b) → ptree_get(id2, genv_symb(ge)) == SOME(b) → id1 == id2", meson([ranges]))
  let mk_fields = lemma(
    "genv_mkgenv_fields",
    "∀ public : List[Positive], ∀ symb : \{genv_st}, ∀ defs : \{genv_dt}, ∀ n : Positive, genv_wf(symb, defs, n) → genv_public(mkgenv(public, symb, defs, n)) == public && genv_symb(mkgenv(public, symb, defs, n)) == symb && genv_defs(mkgenv(public, symb, defs, n)) == defs && genv_next(mkgenv(public, symb, defs, n)) == n",
    seq([
      strip(), have("dest_genv(mk_genv(((public : List[Positive]), (symb : \{genv_st}), (defs : \{genv_dt}), (n : Positive)))) == (public, symb, defs, n)",
        asm_rw([@equal.gsym(@bool.conjunct2(tybij))] + pairs)), asm_rw(fields + [thm("mkgenv")] + pairs),
    ]),
  )
  let add_wf = lemma(
    "genv_add_global_wf",
    ge + "∀ ig : (Positive, Globdef[F, V]), genv_wf(ptree_set(FST(ig), genv_next(ge), genv_symb(ge)), ptree_set(genv_next(ge), SND(ig), genv_defs(ge)), pos_succ(genv_next(ge)))",
    seq([
      gens, rw([wf, thm("ptree_gsspec")]), @tactics.repeat_tac(@tactics.conj_tac), gens,
      @tactics.repeat_tac(@class.cond_cases_tac),
      asm_rw([@ind_types.injectivity("option")]), strip(), subst_vars(),
      meson([thm("Plt_succ"), thm("Plt_trans_succ"), thm("Plt_strict"), sr, dr, vi]),
    ]),
  )
  let _ = lemma(
    "genv_add_global_fields",
    ge + "∀ ig : (Positive, Globdef[F, V]), genv_public(genv_add_global(ge, ig)) == genv_public(ge) && genv_symb(genv_add_global(ge, ig)) == ptree_set(FST(ig), genv_next(ge), genv_symb(ge)) && genv_defs(genv_add_global(ge, ig)) == ptree_set(genv_next(ge), SND(ig), genv_defs(ge)) && genv_next(genv_add_global(ge, ig)) == pos_succ(genv_next(ge))",
    seq([rw([thm("genv_add_global")]), asm_simp([mk_fields, add_wf])]),
  )
  let empty = lemma(
    "genv_empty_genv_wf",
    "genv_wf((ptree_empty : \{genv_st}), (ptree_empty : \{genv_dt}), XH)",
    rw([wf, thm("ptree_gempty"), @ind_types.distinctness("option")]),
  )
  let _ = lemma(
    "genv_empty_genv_fields",
    "∀ public : List[Positive], genv_public((genv_empty_genv(public) : Genv[F, V])) == public && genv_symb((genv_empty_genv(public) : Genv[F, V])) == ptree_empty && genv_defs((genv_empty_genv(public) : Genv[F, V])) == ptree_empty && genv_next((genv_empty_genv(public) : Genv[F, V])) == XH",
    seq([rw([thm("genv_empty_genv")]), asm_simp([mk_fields, empty])]),
  )
  let _ = lemma(
    "genv_add_globals_app",
    "∀ gl2 : List[(Positive, Globdef[F, V])], ∀ gl1 : List[(Positive, Globdef[F, V])], ∀ ge : Genv[F, V], genv_add_globals(ge, APPEND(gl1, gl2)) == genv_add_globals(genv_add_globals(ge, gl1), gl2)",
    rw([thm("genv_add_globals"), thm("fold_left_app")]),
  )
}

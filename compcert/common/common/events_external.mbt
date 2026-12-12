// CompCert's common/Events.v (v3.18), finite external-call semantics.
// Each concrete operation has its original introduction rules. The
// dispatcher uses Builtins.lookup_builtin_function for both built-in
// and runtime functions, and the abstract families for external code.

///|
fn define_external_calls() -> Unit raise {
  let _ = inductive("volatile_load", [("volatile_load", "(Senv, Memory_chunk, Mem, Positive, Word[64], List[Event], Val) -> Bool")], [
    "senv_block_is_volatile(ge, b) && senv_find_symbol(ge, id) == SOME(b) && eventval_match(ge, ev, type_of_chunk(chunk), v) → volatile_load(ge, chunk, m, b, ofs, CONS(Event_vload(chunk, id, ofs, ev), NIL), val_load_result(chunk, v))",
    "!senv_block_is_volatile(ge, b) && mem_loadv(chunk, m, Vptr(b, ofs)) == SOME(v) → volatile_load(ge, chunk, m, b, ofs, e0, v)",
  ])
  let _ = inductive("volatile_store", [("volatile_store", "(Senv, Memory_chunk, Mem, Positive, Word[64], Val, List[Event], Mem) -> Bool")], [
    "senv_block_is_volatile(ge, b) && senv_find_symbol(ge, id) == SOME(b) && eventval_match(ge, ev, type_of_chunk(chunk), val_load_result(chunk, v)) → volatile_store(ge, chunk, m, b, ofs, v, CONS(Event_vstore(chunk, id, ofs, ev), NIL), m)",
    "!senv_block_is_volatile(ge, b) && mem_storev(chunk, m, Vptr(b, ofs), v) == SOME(m') → volatile_store(ge, chunk, m, b, ofs, v, e0, m')",
  ])
  let sem = (name : String, parameters : String, rules : Array[String]) => {
    let ty = "(\{parameters}Senv, List[Val], Mem, List[Event], Val, Mem) -> Bool"
    let _ = inductive(name, [(name, ty)], rules)
  }
  sem("volatile_load_sem", "Memory_chunk, ", [
    "volatile_load(ge, chunk, m, b, ofs, t, v) → volatile_load_sem(chunk, ge, CONS(Vptr(b, ofs), NIL), m, t, v, m)",
  ])
  sem("volatile_store_sem", "Memory_chunk, ", [
    "volatile_store(ge, chunk, m1, b, ofs, v, t, m2) → volatile_store_sem(chunk, ge, CONS(Vptr(b, ofs), CONS(v, NIL)), m1, t, Vundef, m2)",
  ])
  let hdr = "-size_chunk(mptr)"
  sem("extcall_malloc_sem", "", [
    "mem_alloc(m, \{hdr}, integers_unsigned(sz)) == (m', b) && mem_store(mptr, m', b, \{hdr}, vptrofs(sz)) == SOME(m'') → extcall_malloc_sem(ge, CONS(vptrofs(sz), NIL), m, e0, Vptr(b, integers_zero), m'')",
  ])
  sem("extcall_free_sem", "", [
    "mem_load(mptr, m, b, \{hdr}) == SOME(vptrofs(sz)) && mem_free(m, b, \{hdr}, integers_unsigned(sz)) == SOME(m') → extcall_free_sem(ge, CONS(Vptr(b, integers_zero), NIL), m, e0, Vundef, m')",
    "extcall_free_sem(ge, CONS(vnullptr, NIL), m, e0, Vundef, m)",
  ])
  let src = "integers_unsigned(osrc)"
  let dst = "integers_unsigned(odst)"
  sem("extcall_memcpy_sem", "Int, Int, ", [
    "(al == int_of_num(1) || al == int_of_num(2) || al == int_of_num(4) || al == int_of_num(8)) && sz >= int_of_num(0) && divides(al, sz) && (sz > int_of_num(0) → divides(al, \{src})) && (sz > int_of_num(0) → divides(al, \{dst})) && (!(bsrc == bdst) || \{src} == \{dst} || \{src} + sz <= \{dst} || \{dst} + sz <= \{src}) && mem_loadbytes(m, bsrc, \{src}, sz) == SOME(bytes) && mem_storebytes(m, bdst, \{dst}, bytes) == SOME(m') → extcall_memcpy_sem(sz, al, ge, CONS(Vptr(bdst, odst), CONS(Vptr(bsrc, osrc), NIL)), m, e0, Vundef, m')",
  ])
  sem("extcall_annot_sem", "List[Char], List[Typ], ", [
    "eventval_list_match(ge, args, targs, vargs) → extcall_annot_sem(txt, targs, ge, vargs, m, CONS(Event_annot(txt, args), e0), Vundef, m)",
  ])
  sem("extcall_annot_val_sem", "List[Char], Typ, ", [
    "eventval_match(ge, arg, targ, varg) → extcall_annot_val_sem(txt, targ, ge, CONS(varg, NIL), m, CONS(Event_annot(txt, CONS(arg, NIL)), e0), varg, m)",
  ])
  sem("extcall_debug_sem", "", ["extcall_debug_sem(ge, vargs, m, e0, Vundef, m)"])
  sem("known_builtin_sem", "Builtin_function, ", [
    "builtin_function_sem(bf, vargs) == SOME(vres) → known_builtin_sem(bf, ge, vargs, m, e0, vres, m)",
  ])
  let _ = def("builtin_or_external_sem", "∀ name : List[Char], ∀ sg : Signature, builtin_or_external_sem(name, sg) == (match lookup_builtin_function(name, sg) { SOME(bf) => known_builtin_sem(bf); NONE => external_functions_sem(name, sg) })")
  let _ = def("external_call",
    "(external_call : (External_function) -> (\{extcall_sem_type}))(EF_external(name, sg)) == external_functions_sem(name, sg) && external_call(EF_builtin(name, sg)) == builtin_or_external_sem(name, sg) && external_call(EF_runtime(name, sg)) == builtin_or_external_sem(name, sg) && external_call(EF_vload(chunk)) == volatile_load_sem(chunk) && external_call(EF_vstore(chunk)) == volatile_store_sem(chunk) && external_call(EF_malloc) == extcall_malloc_sem && external_call(EF_free) == extcall_free_sem && external_call(EF_memcpy(sz, al)) == extcall_memcpy_sem(sz, al) && external_call(EF_annot(kind, txt, targs)) == extcall_annot_sem(txt, targs) && external_call(EF_annot_val(kind, txt, targ)) == extcall_annot_val_sem(txt, targ) && external_call(EF_inline_asm(txt, sg, clb)) == inline_assembly_sem(txt, sg) && external_call(EF_debug(kind, dbg, targs)) == extcall_debug_sem",
  )
}

///|
fn split_external_call() -> @tactics.Tactic raise {
  seq([
    @tactics.struct_cases_tac(@bool.ispec(tm("(ef : External_function)"), @ind_types.cases("external_function"))),
    rw([thm("external_call"), thm("builtin_or_external_sem")]),
    @tactics.try_tac(seq([genv_init_cases("lookup_builtin_function", @ind_types.cases("option")), asm_rw([])])),
  ])
}

///|
fn external_sem_cases() -> Array[@kernel.Thm] {
  ["volatile_load_sem", "volatile_store_sem", "extcall_malloc_sem", "extcall_free_sem", "extcall_memcpy_sem", "extcall_annot_sem", "extcall_annot_val_sem", "extcall_debug_sem", "known_builtin_sem"].map(n => thm(n + "_cases"))
}

///|
fn prove_external_calls() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let se = "∀ ge1 : Senv, ∀ ge2 : Senv, senv_equiv(ge1, ge2) → "
  let inv = thm("senv_equiv")
  let sym = lemma("senv_equiv_sym", "∀ ge1 : Senv, ∀ ge2 : Senv, senv_equiv(ge1, ge2) → senv_equiv(ge2, ge1)", seq([rw([inv]), meson([])]))
  let one = lemma("eventval_match_equiv",
    se + "(∀ ev : Eventval, ∀ ty : Typ, ∀ v : Val, eventval_match(ge2, ev, ty, v) == eventval_match(ge1, ev, ty, v))",
    seq([rw([inv]), strip(), asm_rw([thm("eventval_match_cases")])]))
  let evpres = thm("eventval_list_match_preserved")
  let el = lemma(
    "eventval_list_match_equiv",
    se + "(∀ evl : List[Eventval], ∀ tyl : List[Typ], ∀ vl : List[Val], eventval_list_match(ge2, evl, tyl, vl) == eventval_list_match(ge1, evl, tyl, vl))",
    seq([
      gens, @tactics.disch_then(h => seq([
        @tactics.mp_tac(@simp.rewrite_rule(ths([inv]))(@drule.match_mp(sym)(h))),
        @tactics.mp_tac(@simp.rewrite_rule(ths([inv]))(h)), meson([evpres]),
      ])),
    ]),
  )
  let preserve_volatile = (name : String, args : String, params : String) => {
    let eq = lemma(
      name + "_equiv", se + "(\{args}\{name}(ge2, \{params}) == \{name}(ge1, \{params}))",
      seq([gens, @tactics.disch_then(h => rw([thm(name + "_cases"), @simp.rewrite_rule(ths([inv]))(h), @drule.match_mp(one)(h)]))]),
    )
    let _ = lemma(name + "_preserved", se + "(\{args}\{name}(ge1, \{params}) → \{name}(ge2, \{params}))", seq([gens, @tactics.disch_then(h => rw([@drule.match_mp(eq)(h)]))]))
    eq
  }
  let va = "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Word[64], "
  let vl = preserve_volatile("volatile_load", va + "∀ t : List[Event], ∀ v : Val, ", "chunk, m, b, ofs, t, v")
  let vs = preserve_volatile("volatile_store", va + "∀ v : Val, ∀ t : List[Event], ∀ m' : Mem, ", "chunk, m, b, ofs, v, t, m'")
  let abstract_family = (name : String) => @bool.gen_all(@drule.match_mp(thm("ec_symbols_preserved"))(@bool.spec_all(thm(name + "_properties"))))
  let _ = lemma(
    "external_call_symbols_preserved",
    "∀ ef : External_function, " + se + "(∀ vargs : List[Val], ∀ m1 : Mem, ∀ t : List[Event], ∀ vres : Val, ∀ m2 : Mem, external_call(ef, ge1, vargs, m1, t, vres, m2) → external_call(ef, ge2, vargs, m1, t, vres, m2))",
    seq([
      gens, @tactics.disch_then(h => seq([
        split_external_call(),
        rw(external_sem_cases() + [@drule.match_mp(vl)(h), @drule.match_mp(vs)(h), @drule.match_mp(one)(h), @drule.match_mp(el)(h)]),
        @tactics.assume_tac(h), meson([abstract_family("external_functions"), abstract_family("inline_assembly")]),
      ])),
    ]),
  )
}

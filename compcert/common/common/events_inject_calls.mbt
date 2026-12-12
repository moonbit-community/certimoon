// CompCert's common/Events.v (v3.18), the injection field for annotations,
// debug events, and builtins, and the full external_call specification.

///|
fn prove_event_pure_injections() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let frame = thm("mem_unchanged_on_refl")
  let start = (name : String) => seq([
    gens, @tactics.disch_tac, @tactics.disch_then(h => event_fields(@simp.rewrite_rule(ths([thm(name + "_cases")]))(h))),
    subst_vars(), @tactics.disch_tac,
  ])
  let _ = lemma(
    "known_builtin_sem_inject",
    "∀ bf : Builtin_function, ∀ ge : Senv, ∀ vargs : List[Val], ∀ m1 : Mem, ∀ t : List[Event], ∀ vres : Val, ∀ m2 : Mem, ∀ f : \{injection_type}, ∀ ge' : Senv, ∀ vargs' : List[Val], ∀ m' : Mem, known_builtin_sem(bf, ge, vargs, m1, t, vres, m2) → val_inject_list(f, vargs, vargs') → (∃ vres' : Val, known_builtin_sem(bf, ge', vargs', m', t, vres', m') && val_inject(f, vres, vres'))",
    seq([rw([thm("known_builtin_sem_cases")]), strip(), subst_vars(), meson([thm("builtin_function_sem_inject")])]),
  )
  let _ = lemma(
    "known_builtin_sem_lessdef",
    "∀ bf : Builtin_function, ∀ ge : Senv, ∀ vargs : List[Val], ∀ m1 : Mem, ∀ t : List[Event], ∀ vres : Val, ∀ m2 : Mem, ∀ ge' : Senv, ∀ vargs' : List[Val], ∀ m' : Mem, known_builtin_sem(bf, ge, vargs, m1, t, vres, m2) → val_lessdef_list(vargs, vargs') → (∃ vres' : Val, known_builtin_sem(bf, ge', vargs', m', t, vres', m') && val_lessdef(vres, vres'))",
    seq([rw([thm("known_builtin_sem_cases")]), strip(), subst_vars(), meson([thm("builtin_function_sem_lessdef")])]),
  )
  let simple = (name : String, params : String, q : String, facts : Array[@kernel.Thm]) =>
    lemma(name + "_mem_inject", q + event_inject_body(name + params, false),
      seq([start(name), @tactics.disch_tac, meson([thm(name + "_rules"), thm("val_inject_undef_l"), frame] + facts)]))
  let _ = simple("known_builtin_sem", "(bf)", "∀ bf : Builtin_function, ", [thm("builtin_function_sem_inject")])
  let _ = simple("extcall_annot_sem", "(txt, targs)", "∀ txt : List[Char], ∀ targs : List[Typ], ", [thm("eventval_list_match_inject")])
  let _ = simple("extcall_debug_sem", "", "", [])
  let _ = lemma("extcall_annot_val_sem_mem_inject",
    "∀ txt : List[Char], ∀ targ : Typ, " + event_inject_body("extcall_annot_val_sem(txt, targ)", false),
    seq([start("extcall_annot_val_sem"), rw([thm("val_inject_list_cons_l"), thm("val_inject_list_nil")]),
      strip(), subst_vars(), meson([thm("extcall_annot_val_sem_rules"), thm("eventval_match_inject"), frame])]))
  let _ = lemma(
    "fixed_external_sem_inject",
    "∀ sem : \{extcall_sem_type}, (" + event_inject_body("sem", false) + ") → (" + event_inject_body("sem", true) + ")",
    seq([@tactics.gen_tac, @tactics.disch_then(h => seq([
      gens, @tactics.repeat_tac(@tactics.disch_tac), event_forward(h, 4),
      @tactics.exists_tac(tm("(f : \{injection_type})")), rw([thm("inject_incr_refl"), thm("inject_separated_refl")]), meson([]),
    ]))]),
  )
}

///|
fn prove_external_call_spec() -> Unit raise {
  let ef = "∀ ef : External_function, "
  let fixed = thm("fixed_external_sem_inject")
  let holds = ["volatile_load_sem_inject", "volatile_store_sem_inject", "extcall_free_sem_inject", "extcall_memcpy_sem_inject", "extcall_annot_sem_mem_inject", "extcall_annot_val_sem_mem_inject", "known_builtin_sem_mem_inject", "extcall_debug_sem_mem_inject"].map(thm)
  let external_families = ["external_functions", "inline_assembly"].map(n => @bool.gen_all(@drule.match_mp(thm("ec_mem_inject"))(@bool.spec_all(thm(n + "_properties")))))
  let generic = lemma("external_call_mem_inject_gen", ef + event_inject_body("external_call(ef)", true),
    seq([@tactics.gen_tac, split_external_call(),
      @tactics.first(@list.List((external_families + [thm("extcall_malloc_sem_inject")]).map(h => @tactics.match_accept_tac(h)) + [
        seq([@tactics.match_mp_tac(fixed), @tactics.first(@list.List(holds.map(h => @tactics.match_accept_tac(h))))]),
      ]))]))
  let properties = ["well_typed_gen", "symbols_preserved", "valid_block", "max_perm", "readonly", "mem_extends", "mem_inject_gen", "trace_length", "receptive", "determ"].map(name => thm("external_call_" + name))
  let _ = lemma("external_call_spec", ef + "extcall_properties(external_call(ef), ef_sig(ef))", seq([
    @tactics.gen_tac, rw([thm("extcall_properties")]), @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac),
      @list.List(properties.map(h => @tactics.first(@list.List([@tactics.match_accept_tac(h), meson([h])]))))),
  ]))
  let _ = lemma("external_call_mem_inject",
    ef + "∀ ge : Genv[F, V], ∀ vargs : List[Val], ∀ m1 : Mem, ∀ t : List[Event], ∀ vres : Val, ∀ m2 : Mem, ∀ f : \{injection_type}, ∀ m1' : Mem, ∀ vargs' : List[Val], meminj_preserves_globals(ge, f) → external_call(ef, genv_to_senv(ge), vargs, m1, t, vres, m2) → mem_inject(f, m1, m1') → val_inject_list(f, vargs, vargs') → " + event_inject_post("external_call(ef)", true).replace_all(old="ge2", new="genv_to_senv(ge)"),
    seq([@tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_then(h => {
      let args = ["(ef : External_function)", "genv_to_senv((ge : Genv[F, V]))", "genv_to_senv((ge : Genv[F, V]))", "(vargs : List[Val])", "(m1 : Mem)", "(t : List[Event])", "(vres : Val)", "(m2 : Mem)", "(f : \{injection_type})", "(m1' : Mem)", "(vargs' : List[Val])"]
      @tactics.accept_tac(@bool.mp(@bool.ispecl(@list.List(args.map(tm)), generic), @drule.match_mp(thm("meminj_preserves_globals_symbols"))(h)))
    })]))
}

///|
fn prove_external_call_components() -> Unit raise {
  let spec = thm("external_call_spec")
  let defs = ths([thm("external_call"), thm("ef_sig")])
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let check = (name : String, q : String, call : String, op : String, sg : String) =>
    lemma(name, q + "extcall_properties(\{op}, \{sg})",
      seq([gens, @tactics.accept_tac(@simp.rewrite_rule(defs)(@bool.ispec(tm(call), spec)))]))
  let sg = (args : String, ret : String) => "Mksignature(\{args}, \{ret}, cc_default)"
  let ptrs = "CONS(Xptr, CONS(Xptr, NIL))"
  let chunk = "∀ chunk : Memory_chunk, "
  let txt = "∀ txt : List[Char], "
  let tys = "∀ targs : List[Typ], "
  let annot = sg("MAP(inj_type, targs)", "Xvoid")
  let _ = check("volatile_load_ok", chunk, "EF_vload((chunk : Memory_chunk))", "volatile_load_sem(chunk)", sg("CONS(Xptr, NIL)", "xtype_of_chunk(chunk)"))
  let _ = check("volatile_store_ok", chunk, "EF_vstore((chunk : Memory_chunk))", "volatile_store_sem(chunk)", sg("CONS(Xptr, CONS(xtype_of_chunk(chunk), NIL))", "Xvoid"))
  let _ = check("extcall_malloc_ok", "", "EF_malloc", "extcall_malloc_sem", sg("CONS(xsize_t, NIL)", "Xptr"))
  let _ = check("extcall_free_ok", "", "EF_free", "extcall_free_sem", sg("CONS(Xptr, NIL)", "Xvoid"))
  let _ = check("extcall_memcpy_ok", "∀ sz : Int, ∀ al : Int, ", "EF_memcpy((sz : Int), (al : Int))", "extcall_memcpy_sem(sz, al)", sg(ptrs, "Xvoid"))
  let _ = check("extcall_annot_ok", txt + tys, "EF_annot(XH, (txt : List[Char]), (targs : List[Typ]))", "extcall_annot_sem(txt, targs)", annot)
  let _ = check("extcall_annot_val_ok", txt + "∀ targ : Typ, ", "EF_annot_val(XH, (txt : List[Char]), (targ : Typ))", "extcall_annot_val_sem(txt, targ)", sg("CONS(inj_type(targ), NIL)", "inj_type(targ)"))
  let _ = check("extcall_debug_ok", tys, "EF_debug(XH, XH, (targs : List[Typ]))", "extcall_debug_sem", annot)
  let _ = check("builtin_or_external_sem_ok", "∀ name : List[Char], ∀ sg : Signature, ", "EF_builtin((name : List[Char]), (sg : Signature))", "builtin_or_external_sem(name, sg)", "sg")
  let known = thm("known_builtin_sem_cases")
  let direct = seq([rw([known]), strip(), subst_vars(), asm_rw([])])
  let _ = lemma(
    "known_builtin_ok", "∀ bf : Builtin_function, extcall_properties(known_builtin_sem(bf), builtin_function_sig(bf))",
    seq([@tactics.gen_tac, rw([thm("extcall_properties")]), @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
      seq([direct, meson([thm("builtin_function_sem_type")])]), direct, direct, direct, direct,
      @tactics.match_accept_tac(thm("known_builtin_sem_extends")),
      seq([@tactics.match_mp_tac(thm("fixed_external_sem_inject")), @tactics.match_accept_tac(thm("known_builtin_sem_mem_inject"))]),
      seq([direct, rw([thm("e0"), @lists.thm("LENGTH")]), arith()]),
      seq([@tactics.match_mp_tac(thm("extcall_output_receptive")), direct, rw([thm("output_trace"), thm("e0")])]),
      seq([direct, rw([thm("match_traces_e0")]), meson([@ind_types.injectivity("option")])]),
    ]))]),
  )
}

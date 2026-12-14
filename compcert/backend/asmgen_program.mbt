// CompCert v3.18, backend/Asmgenproof0.v and riscV/Asmgenproof.v.
// See asmgen.mbt for the license. Reloc is fixed for a whole program.
// First relate the tail-recursive translator to structural recursion,
// including the case where translation fails in the middle of a body.
// The asmgen_* files cover Asmgenproof0 through tail_nolabel_is_tail
// and Asmgenproof through return_address_exists except exec_straight_exec
// and exec_straight_at. Those two require the straight-line execution
// relation in Asmgenproof0. Its stack invariant and the rest of Asmgenproof
// belong to the Mach to Asm simulation.

///|
let asmgen_translated : String = asmgen_reloc + asmgen_function +
  "∀ tf : Asm_function, asmgen_transf_function(reloc, f) == OK(tf) → "

///|
let asmgen_context : String = asmgen_reloc +
  "∀ p : Mach_program, ∀ tp : Asm_program, asmgen_match_prog(reloc, p, tp) → "

///|
fn prove_asmgen_program() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let bind = thm("bind")
  let res = "Res[Asm_code]"
  let kont = "(Asm_code) -> " + res
  let split = seq([gens, cases_on("x", res, "res"), rw([bind])])
  let assoc = @tactics.prove(tm((
    $|∀ x : \{res}, ∀ f : \{kont}, ∀ g : \{kont},
    #|bind(bind(x, f), g) == bind(x, (c : Asm_code) => bind(f(c), g))
  )), split)
  let right = @tactics.prove(tm("∀ x : \{res}, bind(x, (c : Asm_code) => OK(c)) == x"), split)
  lemma("asmgen_transl_code_rec_transl_code", asmgen_args + (
    $|∀ k : \{kont}, asmgen_transl_code_rec(reloc, f, il, ep, k) ==
    #|  bind(asmgen_transl_code(reloc, f, il, ep), k)
  ), seq([
    gen, gen, @lists.list_induct_tac, kildall_asm_rw([
      thm("asmgen_transl_code_rec"), thm("asmgen_transl_code"), assoc, bind,
    ]),
  ]))
  lemma("asmgen_transl_code'_transl_code", asmgen_args +
    "asmgen_transl_code'(reloc, f, il, ep) == asmgen_transl_code(reloc, f, il, ep)",
    rw([thm("asmgen_transl_code'"), thm("asmgen_transl_code_rec_transl_code"), right]))
  let ok = @ind_types.injectivity("res")
  let distinct = @ind_types.distinctness("res")
  let fits = "list_length_z(asm_fn_code(tf)) <= " + asmgen_max_offset
  let check = @tactics.prove(tm(asmgen_translated +
    "asmgen_transl_function(reloc, f) == OK(tf) && " + fits), seq([
    rw([thm("asmgen_transf_function")]), gens,
    @tactics.disch_then(h => cminorgen_binds(1, h, (_, last) => seq([
      @tactics.mp_tac(last), @class.cond_cases_tac,
      rw([distinct, @equal.gsym(distinct), ok]), @tactics.strip_tac, subst_vars(),
      kildall_asm_rw([]), @tactics.match_mp_tac(@int.int_arith(tm(
        "∀ x : Int, ∀ y : Int, !(x < y) → y <= x"))), kildall_asm_rw([]),
    ]))),
  ]))
  lemma("asmgen_transf_function_no_overflow", asmgen_translated + fits, seq([
    gens, @tactics.disch_then(h => @tactics.accept_tac(@bool.conjunct2(@drule.match_mp(check)(h)))),
  ]))
  lemma("asmgen_transf_function_inv", asmgen_translated + (
    #|(∃ tc : Asm_code, asmgen_transl_code(reloc, f, mach_fn_code(f), T) == OK(tc) &&
    #|  tf == Asm_Mkfunction(mach_fn_sig(f),
    #|    CONS(Asm_Pallocframe(mach_fn_stacksize(f), mach_fn_link_ofs(f)),
    #|      asmgen_storeind_ptr(Asm_X1, Asm_X2, mach_fn_retaddr_ofs(f),
    #|        CONS(Asm_Pcfi_rel_offset(ptrofs_to_int(mach_fn_retaddr_ofs(f))), tc)))))
  ), seq([
    gens, @tactics.disch_then(h => {
      let body = @simp.rewrite_rule(@list.List([
        thm("asmgen_transl_function"), thm("asmgen_transl_code'_transl_code"),
      ]))(@bool.conjunct1(@drule.match_mp(check)(h)))
      cminorgen_binds(1, body, (facts, last) => {
        let code = @kernel.rand(@kernel.rand(@kernel.concl(facts[0])))
        let tf = @simp.rewrite_rule(@list.List([ok]))(last)
        seq([@tactics.exists_tac(code), rw([facts[0], @equal.sym(tf)])])
      })
    }),
  ]))
  let programs = asmgen_reloc + "∀ p : Mach_program, ∀ tp : Asm_program, "
  def("asmgen_match_prog", programs + (
    #|asmgen_match_prog(reloc, p, tp) == match_program(linker_fundef, linker_unit,
    #|  (cu : Mach_program) => (f : Mach_fundef) => (tf : Asm_fundef) =>
    #|    asmgen_transf_fundef(reloc, f) == OK(tf),
    #|  (x : Unit) => (y : Unit) => x == y, p, tp)
  ))
  lemma("asmgen_transf_program_match", programs + (
    #|asmgen_transf_program(reloc, p) == OK(tp) → asmgen_match_prog(reloc, p, tp)
  ), seq([
    rw([thm("asmgen_match_prog"), thm("asmgen_transf_program")]),
    @tactics.match_accept_tac(thm("match_transform_partial_program")),
  ]))
  let ctx = asmgen_context
  let program = [thm("asmgen_match_prog"), thm("match_program")]
  let translate = (name : String) => seq([
    rw(program), gens,
    @tactics.disch_then(h => @tactics.match_accept_tac(@drule.match_mp(thm(name))(h))),
  ])
  lemma("asmgen_symbols_preserved", ctx + (
    #|(∀ s : Positive, genv_find_symbol(genv_globalenv(tp), s) == genv_find_symbol(genv_globalenv(p), s))
  ), translate("genv_find_symbol_match"))
  lemma("asmgen_senv_preserved", ctx +
    "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))",
    translate("genv_senv_match"))
  lemma("asmgen_functions_translated", ctx + (
    #|(∀ b : Positive, ∀ f : Mach_fundef, genv_find_funct_ptr(genv_globalenv(p), b) == SOME(f) →
    #| (∃ tf : Asm_fundef, genv_find_funct_ptr(genv_globalenv(tp), b) == SOME(tf) &&
    #|   asmgen_transf_fundef(reloc, f) == OK(tf)))
  ), seq([
    rw(program), gens, @tactics.disch_then(h => {
      let translated = @drule.match_mp(thm("genv_find_funct_ptr_match"))(h)
      seq([gens, @tactics.disch_then(found =>
        @tactics.mp_tac(@drule.match_mp(translated)(found))), rw([]), op_meson([])])
    }),
  ]))
  lemma("asmgen_functions_transl", ctx + (
    #|(∀ b : Positive, ∀ f : Mach_function, ∀ tf : Asm_function,
    #| genv_find_funct_ptr(genv_globalenv(p), b) == SOME(Internal(f)) →
    #| asmgen_transf_function(reloc, f) == OK(tf) →
    #| genv_find_funct_ptr(genv_globalenv(tp), b) == SOME(Internal(tf)))
  ), seq([
    gens, @tactics.disch_then(h => seq([
      gens, cminorgen_intros(2, fs => @tactics.choose_then(found => seq([
        @tactics.mp_tac(found), rw([thm("asmgen_transf_fundef"), thm("transf_partial_fundef"),
          fs[1], bind, ok]), op_meson([]),
      ]))(cminorgen_apply("asmgen_functions_translated", [h, fs[0]]))),
    ])),
  ]))
}

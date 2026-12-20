// CompCert v3.18, backend/Allocproof.v, global environments and wt_prog.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// The register allocator is an explicit parameter. The global environment
// proofs use the general match lemmas, discarding the compilation-unit
// witness. main_preserved and init_mem_preserved specialize two facts
// used in initial_states_simulation. The type of each RTL definition is
// recovered from transf_function_inv, including shadowed definitions.

///|
let allocation_program_args : String =
  "∀ ra : \{allocation_regalloc_ty}, ∀ p : Program[Fundef[Rtl_function], Unit], ∀ tp : Ltl_program, "

///|
let allocation_context : String = allocation_program_args + "allocation_match_prog(ra, p, tp) → "

///|
fn define_allocation_program() -> Unit raise {
  def("allocation_match_prog", allocation_program_args + (
    #|allocation_match_prog(ra, p, tp) == match_program(linker_fundef, linker_unit,
    #|  (cu : Program[Fundef[Rtl_function], Unit]) => (f : Fundef[Rtl_function]) => (tf : Ltl_fundef) =>
    #|    allocation_transf_fundef(ra, f) == OK(tf),
    #|  (x : Unit) => (y : Unit) => x == y, p, tp)
  ))
}

///|
fn prove_allocation_program() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = allocation_context
  let matched = thm("allocation_match_prog")
  let program = [matched, thm("match_program")]
  let translate = (name : String) => seq([
    rw(program), gens,
    @tactics.disch_then(h => @tactics.match_accept_tac(@drule.match_mp(thm(name))(h))),
  ])
  lemma("allocation_transf_program_match", allocation_program_args + (
    #|allocation_transf_program(ra, p) == OK(tp) → allocation_match_prog(ra, p, tp)
  ), seq([rw([matched, thm("allocation_transf_program")]),
    @tactics.match_accept_tac(thm("match_transform_partial_program"))]))
  lemma("allocation_symbols_preserved", ctx + (
    #|(∀ s : Positive, genv_find_symbol(genv_globalenv(tp), s) == genv_find_symbol(genv_globalenv(p), s))
  ), translate("genv_find_symbol_match"))
  lemma("allocation_senv_preserved", ctx +
    "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))",
    translate("genv_senv_match"))
  lemma("allocation_init_mem_preserved", ctx +
    "(∀ m : Mem, genv_init_mem(p) == SOME(m) → genv_init_mem(tp) == SOME(m))",
    translate("genv_init_mem_match"))
  lemma("allocation_main_preserved", ctx + "prog_main(tp) == prog_main(p)",
    seq([rw([matched]), gens, @tactics.disch_then(h => @tactics.accept_tac(@drule.match_mp(thm("match_program_main"))(h)))]))
  for (name, lookup, arg, ty) in [
    ("functions_translated", "genv_find_funct", "v", "Val"),
    ("function_ptr_translated", "genv_find_funct_ptr", "b", "Positive"),
  ] {
    lemma("allocation_" + name, ctx + (
      $|(∀ \{arg} : \{ty}, ∀ f : Fundef[Rtl_function], \{lookup}(genv_globalenv(p), \{arg}) == SOME(f) →
      $| (∃ tf : Ltl_fundef, \{lookup}(genv_globalenv(tp), \{arg}) == SOME(tf) && allocation_transf_fundef(ra, f) == OK(tf)))
    ), seq([
      rw(program), gens, @tactics.disch_then(h => {
        let translated = @drule.match_mp(thm(lookup + "_match"))(h)
        seq([gens, @tactics.disch_then(found =>
          @tactics.mp_tac(@drule.match_mp(translated)(found))), rw([]), op_meson([])])
      }),
    ]))
  }

  let fundef = "∀ f : Fundef[Rtl_function], ∀ tf : Ltl_fundef, allocation_transf_fundef(ra, f) == OK(tf) → "
  lemma("allocation_transf_fundef_wt", "∀ ra : \{allocation_regalloc_ty}, " + fundef + (
    #| rtltyping_wt_fundef(f) && ltl_funsig(tf) == rtl_funsig(f)
  ), seq([
    gens, @tactics.thenl(seq([cases_on("f", "Fundef[Rtl_function]", "fundef"),
    rw([thm("allocation_transf_fundef"), thm("transf_partial_fundef"), thm("rtltyping_wt_fundef"),
      thm("rtl_funsig"), @ind_types.injectivity("res")])]), @list.List([
      @tactics.disch_then(h => cminorgen_binds(1, h, (xs, eq) => {
        let result = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(eq)
        let inv = @drule.match_mp(thm("allocation_transf_function_inv"))(xs[0])
        seq([@tactics.mp_tac(inv),
          rw([@equal.sym(result), thm("ltl_funsig"), thm("allocation_transf_function_spec"), thm("allocation_entry_spec")]),
          @tactics.strip_tac, op_meson([])])
      })),
      @tactics.disch_then(h => rw([@equal.sym(h), thm("ltl_funsig")])),
    ])),
  ]))
  let typed = thm("allocation_transf_fundef_wt")
  lemma("allocation_sig_function_translated",
    ctx + "(\{fundef} ltl_funsig(tf) == rtl_funsig(f))", op_meson([typed]))
  let in_left = @tactics.prove(@common.tm((
    #|∀ r : (A, B) -> Bool, ∀ l : List[A], ∀ l' : List[B], list_forall2(r, l, l') →
    #|  (∀ x : A, MEM(x, l) → (∃ y : B, MEM(y, l') && r(x, y)))
  )), seq([@tactics.match_mp_tac(thm("list_forall2_induct")), rw([@lists.thm("MEM")]), op_meson([])]))
  lemma("allocation_wt_prog", ctx + "rtltyping_wt_program(p)", seq([
    gens, rw(program + [thm("match_program_gen"), thm("rtltyping_wt_program")]),
    @tactics.disch_then(h => {
      let left = @drule.match_mp(in_left)(@bool.conjunct1(h))
      seq([gens, @tactics.disch_then(mem => {
        let pair = @simp.rewrite_rule(@list.List([
          thm("match_ident_globdef"), @pair.thm("SND"), thm("match_globdef_fun_l"),
        ]))(@drule.match_mp(left)(mem))
        seq([@tactics.strip_assume_tac(pair), op_meson([typed])])
      })])
    }),
  ]))

  lemma("allocation_find_function_translated", ctx + (
    $|(∀ ros : Sum[Positive, Positive], ∀ rs : \{rtlgen_rs}, ∀ fd : Fundef[Rtl_function],
    #| ∀ ros' : Sum[Mreg, Positive], ∀ e : Allocation_eqs, ∀ e' : Allocation_eqs, ∀ ls : Ltl_locset,
    #| rtl_find_function(genv_globalenv(p), ros, rs) == SOME(fd) →
    #| allocation_add_equation_ros(ros, ros', e) == SOME(e') →
    #| allocation_satisf(rs, ls, e') →
    #| (∃ tfd : Ltl_fundef, ltl_find_function(genv_globalenv(tp), ros', ls) == SOME(tfd) &&
    #|    allocation_transf_fundef(ra, fd) == OK(tfd)))
  ), seq([
    gens, @tactics.disch_then(h => {
      let get = (name : String) => @drule.match_mp(thm("allocation_" + name))(h)
      let opt = [@ind_types.distinctness("option"), @ind_types.injectivity("option")]
      let rules = [thm("rtl_find_function"), thm("ltl_find_function"),
        thm("allocation_add_equation_ros"), get("symbols_preserved")] + opt
      let split = seq([cases_on("ros'", "Sum[Mreg, Positive]", "sum"), rw(rules)])
      seq([
        gens, @tactics.thenl(cases_on("ros", "Sum[Positive, Positive]", "sum"), @list.List([
          seq([
            split, @tactics.disch_then(hf => @tactics.disch_then(add => seq([
              rw([@equal.sym(add)]),
              @tactics.disch_then(sat =>
                @tactics.mp_tac(@drule.match_mp(thm("allocation_add_equation_lessdef"))(sat))),
              rw([thm("allocation_ekind"), thm("allocation_ereg"), thm("allocation_eloc"),
                thm("allocation_sel_val"), thm("val_lessdef_iff")]),
              @tactics.thenl(@tactics.strip_tac, @list.List([
                seq([@tactics.mp_tac(@drule.match_mp(get("functions_translated"))(hf)), kildall_asm_rw([])]),
                seq([@tactics.mp_tac(hf), kildall_asm_rw([thm("genv_find_funct")] + opt)]),
              ])),
            ]))),
          ]),
          seq([
            split, @class.cond_cases_tac, kildall_asm_rw(opt),
            kildall_split("genv_find_symbol(genv_globalenv((p : Program[Fundef[Rtl_function], Unit])), (a' : Positive))", "option"),
            kildall_asm_rw(opt), @tactics.disch_then(hf => seq([
              @tactics.disch_tac, @tactics.disch_tac,
              @tactics.accept_tac(@drule.match_mp(get("function_ptr_translated"))(hf)),
            ])),
          ]),
        ])),
      ])
    }),
  ]))
}

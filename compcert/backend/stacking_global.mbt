// CompCert v3.18, backend/Stackingproof.v. See stacking.mbt for the license.
// A successful indirect call identifies a function block in the
// injection's fixed domain. A direct call uses symbol preservation.

///|
let stacking_context : String =
  "∀ p : Linear_program, ∀ tp : Mach_program, stacking_match_prog(p, tp) → "

///|
fn stacking_injected_function() -> @kernel.Thm raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let env = "∀ ge : Linear_genv, ∀ j : \{op_injection_type}, ∀ m : Mem, "
  let fixed = @tactics.prove(tm(env + (
    #|∀ b : Positive, ∀ f : Linear_fundef,
    #|m_pred(globalenv_inject(ge, j), m) → genv_find_funct_ptr(ge, b) == SOME(f) →
    #|j(b) == SOME((b, int_of_num(0)))
  )), seq([rw([thm("globalenv_inject_pred"), thm("globalenv_preserved")]), strip, op_meson([])]))
  @tactics.prove(tm(env + (
    #|∀ v : Val, ∀ v' : Val, ∀ f : Linear_fundef,
    #|m_pred(globalenv_inject(ge, j), m) → val_inject(j, v, v') → genv_find_funct(ge, v) == SOME(f) →
    #|(∃ b : Positive, v' == Vptr(b, integers_zero) && genv_find_funct_ptr(ge, b) == SOME(f))
  )), seq([
    gens, cminorgen_intros(3, h => {
      let b = tm("(b : Positive)")
      @tactics.x_choose_then(b)(eq => {
        let ptr = @simp.rewrite_rule(@list.List([eq, thm("genv_find_funct_find_funct_ptr")]))(h[2])
        let identity = @drule.match_mp(@drule.match_mp(fixed)(h[0]))(ptr)
        seq([
          @tactics.exists_tac(b), @tactics.mp_tac(h[1]),
          rw([ptr, eq, thm("val_inject_ptr_l"), identity, @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]),
          strip, subst_vars(), rw([thm("val_integers_add_repr_zero")]),
        ])
      })(cminorgen_apply("genv_find_funct_inv", [h[2]]))
    }),
  ]))
}

///|
fn prove_stacking_globalenvs() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = stacking_context
  let program = [thm("stacking_match_prog"), thm("match_program")]
  let translate = (name : String) => seq([
    rw(program), gens,
    @tactics.disch_then(h => @tactics.match_accept_tac(@drule.match_mp(thm(name))(h))),
  ])
  lemma("stacking_symbols_preserved", ctx + (
    #|(∀ s : Positive, genv_find_symbol(genv_globalenv(tp), s) == genv_find_symbol(genv_globalenv(p), s))
  ), translate("genv_find_symbol_match"))
  lemma("stacking_senv_preserved", ctx +
    "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))",
    translate("genv_senv_match"))
  for (name, lookup, arg, ty) in [
    ("functions_translated", "genv_find_funct", "v", "Val"),
    ("function_ptr_translated", "genv_find_funct_ptr", "b", "Positive"),
  ] {
    lemma("stacking_" + name, ctx + (
      $|(∀ \{arg} : \{ty}, ∀ f : Linear_fundef, \{lookup}(genv_globalenv(p), \{arg}) == SOME(f) →
      $| (∃ tf : Mach_fundef, \{lookup}(genv_globalenv(tp), \{arg}) == SOME(tf) && stacking_transf_fundef(f) == OK(tf)))
    ), seq([
      rw(program), gens, @tactics.disch_then(h => {
        let translated = @drule.match_mp(thm(lookup + "_match"))(h)
        seq([gens, @tactics.disch_then(found =>
          @tactics.mp_tac(@drule.match_mp(translated)(found))), rw([]), op_meson([])])
      }),
    ]))
  }
  let result = @ind_types.injectivity("res")
  lemma("stacking_sig_preserved", (
    #|∀ f : Linear_fundef, ∀ tf : Mach_fundef, stacking_transf_fundef(f) == OK(tf) →
    #|mach_funsig(tf) == linear_funsig(f)
  ), seq([
    gens, @tactics.thenl(seq([
      cases_on("f", "Linear_fundef", "fundef"),
      rw([thm("stacking_transf_fundef"), thm("transf_partial_fundef"), thm("linear_funsig"), result]),
    ]), @list.List([
      @tactics.disch_then(h => cminorgen_binds(1, h, (xs, eq) => {
        let internal = @simp.rewrite_rule(@list.List([result]))(eq)
        let body = cminorgen_apply("stacking_unfold_transf_function", [xs[0]])
        rw([@equal.sym(internal), body, thm("mach_funsig"), thm("mach_fn_sig")])
      })),
      @tactics.disch_then(h => rw([@equal.sym(h), thm("mach_funsig")])),
    ])),
  ]))
  let injected = stacking_injected_function()
  lemma("stacking_find_function_translated", ctx + (
    $|(∀ j : \{op_injection_type}, ∀ ls : Linear_locset, ∀ rs : Mach_regset, ∀ m : Mem,
    #| ∀ ros : Sum[Mreg, Positive], ∀ f : Linear_fundef,
    #| stacking_agree_regs(j, ls, rs) → m_pred(globalenv_inject(genv_globalenv(p), j), m) →
    #| linear_find_function(genv_globalenv(p), ros, ls) == SOME(f) →
    #| (∃ bf : Positive, ∃ tf : Mach_fundef, mach_find_function_ptr(genv_globalenv(tp), ros, rs) == SOME(bf) &&
    #|   genv_find_funct_ptr(genv_globalenv(tp), bf) == SOME(tf) && stacking_transf_fundef(f) == OK(tf)))
  ), seq([
    gens, @tactics.disch_then(matched => {
      let symbols = cminorgen_apply("stacking_symbols_preserved", [matched])
      let pointers = cminorgen_apply("stacking_function_ptr_translated", [matched])
      let finish = (found : @kernel.Thm, extra : Array[@kernel.Thm]) => {
        let b = @kernel.rand(@equal.lhs(@kernel.concl(found)))
        let tf = tm("(tf : Mach_fundef)")
        @tactics.x_choose_then(tf)(facts => seq([
          @tactics.exists_tac(b), @tactics.exists_tac(tf),
          kildall_asm_rw([thm("mach_find_function_ptr"), symbols] + extra),
          @tactics.accept_tac(facts),
        ]))(@drule.match_mp(pointers)(found))
      }
      seq([
        gens, @tactics.thenl(cases_on("ros", "Sum[Mreg, Positive]", "sum"), @list.List([
          seq([
            rw([thm("linear_find_function")]), cminorgen_intros(3, h => {
              let reg = @bool.spec(tm("(a : Mreg)"), cminorgen_apply("stacking_agree_reg", [h[0]]))
              let ptr = @drule.match_mp(@drule.match_mp(@drule.match_mp(injected)(h[1]))(reg))(h[2])
              @tactics.choose_then(pair => finish(@bool.conjunct2(pair), [@bool.conjunct1(pair)]))(ptr)
            }),
          ]),
          seq([
            rw([thm("linear_find_function")]),
            kildall_split("genv_find_symbol(genv_globalenv((p : Linear_program)), (a : Positive))", "option"),
            kildall_asm_rw([@ind_types.distinctness("option")]),
            cminorgen_intros(3, h => finish(h[2], [])),
          ]),
        ])),
      ])
    }),
  ]))
}

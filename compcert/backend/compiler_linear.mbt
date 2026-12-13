// CompCert v3.18, driver/Compiler.v. See LICENSE for the INRIA
// Non-Commercial License. This fragment of transf_rtl_program starts
// at Allocation and stops before Stacking. Register allocation and
// Linearize's block order are inputs checked by their respective
// validators. As in partial_if, Debugvar runs only when requested.
// The Clight entry point uses semantics2 and omits the RTL optimizations.

///|
fn prove_compiler_rtl_to_linear() -> Unit raise {
  let params = "∀ ra : \{allocation_regalloc_ty}, " + linearize_oracle_arg +
    "∀ debug : Bool, ∀ p : Program[Fundef[Rtl_function], Unit], "
  let result = "compiler_rtl_to_linear(ra, enumerate_aux, debug, p)"
  def("compiler_rtl_to_linear", params + result + (
    #| == bind(allocation_transf_program(ra, p), (ltl : Ltl_program) =>
    #|      bind(linearize_transf_program(enumerate_aux, tunneling_tunnel_program(ltl)),
    #|        (linear : Linear_program) =>
    #|          if debug { debugvar_transf_program(cleanuplabels_transf_program(linear)) }
    #|          else { OK(cleanuplabels_transf_program(linear)) }))
  ))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let compose = (a : @kernel.Thm, b : @kernel.Thm) =>
    cminorgen_apply("smallstep_compose_forward_simulations", [a, b])
  let total = (name : String, p : @kernel.Term) => {
    let match_prog = @bool.spec(p, thm(name + "_transf_program_match"))
    cminorgen_apply(name + "_transf_program_correct", [match_prog])
  }
  let partial = (name : String, ok : @kernel.Thm) => {
    let match_prog = cminorgen_apply(name + "_transf_program_match", [ok])
    cminorgen_apply(name + "_transf_program_correct", [match_prog])
  }
  let success = (ok : @kernel.Thm) => @kernel.rand(@equal.rhs(@kernel.concl(ok)))
  let through = (debug : Bool) => seq([
    rw([thm("compiler_rtl_to_linear")]),
    @tactics.disch_then(h => cminorgen_binds(2, h, (steps, last) => {
      let allocated = cminorgen_apply("allocation_transf_program_correct", [steps[0]])
      let tunneled = compose(allocated, total("tunneling", success(steps[0])))
      let linear = compose(tunneled, partial("linearize", steps[1]))
      let clean = compose(linear, total("cleanuplabels", success(steps[1])))
      if debug {
        @tactics.accept_tac(compose(clean, partial("debugvar", last)))
      } else {
        let result_eq = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(last)
        rw([@equal.sym(result_eq), clean])
      }
    })),
  ])
  lemma("compiler_rtl_to_linear_correct", params + (
    $|∀ tp : Linear_program, \{result} == OK(tp) →
    #|  smallstep_forward_simulation(rtl_semantics(p), linear_semantics(tp))
  ), seq([
    gens, @tactics.thenl(@class.bool_cases_tac(@common.tm("(debug : Bool)")),
      @list.List([through(true), through(false)])),
  ]))
}

///|
fn prove_compiler_clight_to_linear() -> Unit raise {
  let params = selection_options + "∀ likely : \{rtlgen_likely}, ∀ ra : \{allocation_regalloc_ty}, " +
    linearize_oracle_arg + "∀ debug : Bool, ∀ p : Clight_program, "
  let result = "compiler_clight_to_linear(\{selection_flags}, likely, ra, enumerate_aux, debug, p)"
  def("compiler_clight_to_linear", params + result + (
    $| == bind(compiler_clight_to_rtl(\{selection_flags}, likely, p),
    #|      compiler_rtl_to_linear(ra, enumerate_aux, debug))
  ))
  lemma("compiler_clight_to_linear_correct", params + (
    $|∀ tp : Linear_program, \{result} == OK(tp) →
    #|  smallstep_forward_simulation(clight_semantics2(p), linear_semantics(tp))
  ), seq([
    rw([thm("compiler_clight_to_linear")]), @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(h => @tactics.choose_then(parts => {
      let front = cminorgen_apply("compiler_clight_to_rtl_correct", [@bool.conjunct1(parts)])
      let back = cminorgen_apply("compiler_rtl_to_linear_correct", [@bool.conjunct2(parts)])
      @tactics.accept_tac(cminorgen_apply("smallstep_compose_forward_simulations", [front, back]))
    })(cminorgen_apply("bind_inversion", [h]))),
  ]))
}

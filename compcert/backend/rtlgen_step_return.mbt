// CompCert v3.18, backend/RTLgenproof.v. See rtlgen.mbt for the license.
// Falling off the end of a function returns Vundef. An explicit return
// can also evaluate a value before the common return instruction.

///|
fn prove_rtlgen_return() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma("rtlgen_tr_fun_stacksize", (
    #|∀ tf : Rtl_function, ∀ map : Rtlgen_mapping, ∀ f : Cminorsel_function,
    #|∀ ngoto : Ptree_tree[Positive], ∀ nret : Positive, ∀ rret : Option[Positive],
    #|rtlgen_tr_fun(tf, map, f, ngoto, nret, rret) → rtl_fn_stacksize(tf) == cminorsel_fn_stackspace(f)
  ), seq([rw([thm("rtlgen_tr_fun_cases")]), op_meson([])]))
  lemma("rtlgen_return_cont", (
    #|∀ c : Ptree_tree[Rtl_instruction], ∀ map : Rtlgen_mapping, ∀ k : Cminorsel_cont,
    #|∀ nd : Positive, ∀ nexits : List[Positive], ∀ ngoto : Ptree_tree[Positive],
    #|∀ nret : Positive, ∀ rret : Option[Positive], ∀ cs : List[Rtl_stackframe],
    #|rtlgen_tr_cont(c, map, k, nd, nexits, ngoto, nret, rret, cs) → cminorsel_is_call_cont(k) →
    #|  rtlgen_match_stacks(k, cs) && ptree_get(nd, c) == SOME(Ireturn(rret))
  ), seq([
    gens, cases_on("k", "Cminorsel_cont", "cminorsel_cont"), rw([thm("cminorsel_is_call_cont")]),
    @tactics.disch_tac, cminorgen_invert("rtlgen_tr_cont", [
      @ind_types.distinctness("cminorsel_cont"), @ind_types.injectivity("cminorsel_cont"),
    ]), @simp.asm_rewrite_tac(@list.List([])),
  ]))
}

///|
fn rtlgen_step_return(i : Int) -> @tactics.Tactic {
  g => {
    let fact = (name : String) => cminorgen_fact(g, name)
    let frame = cminorgen_apply("rtlgen_tr_fun_stacksize", [fact("rtlgen_tr_fun")])
    let cont = fact("rtlgen_tr_cont")
    let (stack, at) = @bool.conj_pair(if i == 2 {
      cminorgen_apply("rtlgen_return_cont", [cont, fact("cminorsel_is_call_cont")])
    } else {
      cminorgen_apply("rtlgen_match_stacks_call_cont", [cont])
    })
    let start = rtlgen_step_start(g)
    let ge = @kernel.rand(@kernel.concl(fact("rtlgen_expr_genvs")))
    let leave = (ext : @kernel.Thm, rs : @kernel.Term, prefix : Array[@kernel.Thm]) => {
      let release = cminorgen_apply("mem_free_parallel_extends", [ext, fact("mem_free")])
      @tactics.choose_then(h => {
        let (free, mem) = @bool.conj_pair(h)
        let freed = @equal.subs(@list.List([@equal.sym(frame)]), free)
        let exec = cminorgen_constructor("rtl_step", 9, [at, freed])
        let step = @bool.specl(@list.List([ge, start[0], rs]), exec)
        let value = @basics.strip_comb(@kernel.rand(@kernel.concl(step))).1.unsafe_nth(1)
        let (run, less) = if i == 17 {
          let right = cminorgen_apply("smallstep_plus_right", [prefix[0], step])
          let trace = @bool.spec(@common.tm("(NIL : List[Event])"), right)
          let plus = @simp.rewrite_rule(@list.List([thm("E0_left"), thm("regmap_optget")]))(trace)
          (plus, prefix[2])
        } else {
          let undef = @bool.spec(value, @bool.conjunct2(thm("val_lessdef_rules")))
          (cminorgen_apply("smallstep_plus_one", [step]), undef)
        }
        rtlgen_plus(run, cminorgen_constructor("rtlgen_match_states", 2, [stack, less, mem]))
      })(release)
    }
    if i == 17 {
      rtlgen_step_eval(g, "expr", fact("rtlgen_match_env"), fact("mem_extends"), prefix =>
        leave(prefix[4], @kernel.rand(@kernel.concl(prefix[1])), prefix))(g)
    } else {
      leave(fact("mem_extends"), start[4], [])(g)
    }
  }
}

///|
fn rtlgen_step_assign(g : @tactics.Goal) -> @tactics.Goalstate raise {
  rtlgen_step_eval(g, "expr", cminorgen_fact(g, "rtlgen_match_env"), cminorgen_fact(g, "mem_extends"),
    fields => rtlgen_star(fields[0], rtlgen_match_skip(g, fields[1], fields[4])))(g)
}

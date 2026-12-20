// CompCert v3.18, backend/RTLtyping.v. See rtltyping.mbt for the license.
// The PTree fold stops collecting constraints at the first error. Its
// step and the PC annotation are named here to isolate the fold proof.

///|
fn define_rtltyping_function() -> Unit raise {
  let env = cmty_env
  let at = @lib.coq_string("At PC ")
  let colon = @lib.coq_string(": ")
  def("rtltyping_at_pc", (
    $|∀ pc : Positive, ∀ r : Res[\{env}], rtltyping_at_pc(pc, r) ==
    #|  (match r {
    #|    OK(e) => OK(e);
    $|    Error(m) => Error(CONS(MSG(\{at}), CONS(POS(pc), CONS(MSG(\{colon}), m))))
    #|  })
  ))
  def("rtltyping_type_code_step", (
    $|∀ f : Rtl_function, ∀ r : Res[\{env}], ∀ pc : Positive, ∀ i : Rtl_instruction,
    #|rtltyping_type_code_step(f, r, pc, i) ==
    $|  bind(r, (e : \{env}) => rtltyping_at_pc(pc, rtltyping_type_instr(f, e, i)))
  ))
  def("rtltyping_type_code", (
    $|∀ f : Rtl_function, ∀ e : \{env}, rtltyping_type_code(f, e) ==
    #|  ptree_fold(rtltyping_type_code_step(f), rtl_fn_code(f), OK(e))
  ))
  def("rtltyping_check_params_norepet", (
    #|∀ params : List[Positive], rtltyping_check_params_norepet(params) ==
    $|  (if list_norepet(params) { OK(one) } else { Error(msg(\{@lib.coq_string("duplicate parameters")})) })
  ))
  def("rtltyping_type_function", (
    #|∀ f : Rtl_function, rtltyping_type_function(f) ==
    $|  bind(rtltyping_type_code(f, unityping_initial), (e1 : \{env}) =>
    $|  bind(unityping_set_list(e1, rtl_fn_params(f), proj_sig_args(rtl_fn_sig(f))), (e2 : \{env}) =>
    $|  bind(unityping_solve(Tint, e2), (te : \{cmty_te}) =>
    #|  bind(rtltyping_check_params_norepet(rtl_fn_params(f)), (u : Unit) =>
    #|  bind(rtltyping_check_successor(f, rtl_fn_entrypoint(f)), (v : Unit) => OK(te))))))
  ))
}

///|
// A single characterization covers both soundness and completeness.
// Traverse PTree.elements in fold order while tracking an arbitrary
// assignment satisfying the accumulated constraints.
fn prove_rtltyping_code() -> Unit raise {
  let env = cmty_env
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = "∀ f : Rtl_function, ∀ te : \{cmty_te}, "
  let check = "∀ pc : Positive, ∀ i : Rtl_instruction, ptree_get(pc, rtl_fn_code(f)) == SOME(i) → rtltyping_wt_instr(f, te, i)"
  let loc = @tactics.prove(@common.tm((
    $|∀ te : \{cmty_te}, ∀ pc : Positive, ∀ r : Res[\{env}],
    #|unityping_accept(te, rtltyping_at_pc(pc, r)) == unityping_accept(te, r)
  )), seq([
    gens, cases_on("r", "Res[\{env}]", "res"),
    rw([thm("rtltyping_at_pc"), thm("unityping_accept_error")]),
  ]))
  let step = @tactics.prove(@common.tm(ctx + (
    $|∀ r : Res[\{env}], ∀ pc : Positive, ∀ i : Rtl_instruction,
    #|unityping_accept(te, rtltyping_type_code_step(f, r, pc, i)) ==
    #|  (unityping_accept(te, r) && rtltyping_wt_instr(f, te, i))
  )), cmty_constraints([thm("rtltyping_type_code_step"), loc, thm("rtltyping_type_instr_spec")]))
  let pair = "(Positive, Rtl_instruction)"
  let scan = @tactics.prove(@common.tm(ctx + (
    $|∀ l : List[\{pair}], ∀ r : Res[\{env}],
    $|unityping_accept(te, fold_left((acc : Res[\{env}]) => (p : \{pair}) =>
    #|  rtltyping_type_code_step(f, acc, FST(p), SND(p)), l, r)) ==
    $|  (unityping_accept(te, r) && ALL((p : \{pair}) => rtltyping_wt_instr(f, te, SND(p)), l))
  )), seq([
    @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac,
    @simp.asm_rewrite_tac(@list.List([thm("fold_left"), step, @lists.thm("ALL"), @theorems.thm("CONJ_ASSOC")])),
  ]))
  let elements = @tactics.prove(@common.tm((
    #|∀ c : Ptree_tree[Rtl_instruction], ∀ pc : Positive, ∀ i : Rtl_instruction,
    #|MEM((pc, i), ptree_elements(c)) == (ptree_get(pc, c) == SOME(i))
  )), op_meson([thm("ptree_elements_complete"), thm("ptree_elements_correct")]))
  lemma("rtltyping_type_code_spec", ctx + (
    $|∀ e : \{env}, unityping_accept(te, rtltyping_type_code(f, e)) ==
    $|  (unityping_satisf(te, e) && (\{check}))
  ), rw([thm("rtltyping_type_code"), thm("ptree_fold_spec"), scan, thm("unityping_accept_ok"),
    @equal.gsym(@lists.thm("ALL_MEM")), @pair.thm("FORALL_PAIR_THM"), @pair.thm("SND"), elements]))
  let spec = @simp.rewrite_rule(@list.List([thm("unityping_accept")]))(thm("rtltyping_type_code_spec"))
  lemma("rtltyping_type_code_sound", (
    #|∀ f : Rtl_function, ∀ pc : Positive, ∀ i : Rtl_instruction,
    $|∀ e : \{env}, ∀ e' : \{env}, ∀ te : \{cmty_te},
    #|rtltyping_type_code(f, e) == OK(e') → ptree_get(pc, rtl_fn_code(f)) == SOME(i) →
    #|unityping_satisf(te, e') → rtltyping_wt_instr(f, te, i)
  ), op_meson([spec]))
  lemma("rtltyping_type_code_complete", ctx + (
    $|∀ e : \{env}, (\{check}) → unityping_satisf(te, e) →
    $|  (∃ e' : \{env}, rtltyping_type_code(f, e) == OK(e') && unityping_satisf(te, e'))
  ), op_meson([spec]))
}

///|
fn prove_rtltyping_function() -> Unit raise {
  prove_rtltyping_code()
  let te = cmty_te
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let typing = thm("rtltyping_type_function")
  let check = thm("rtltyping_check_params_norepet")
  let wt = thm("rtltyping_wt_function")
  let norepet = @tactics.prove(@common.tm((
    #|∀ params : List[Positive], ∀ x : Unit,
    #|rtltyping_check_params_norepet(params) == OK(x) → list_norepet(params)
  )), seq([gens, rw([check]), @class.cond_cases_tac, rw([@ind_types.distinctness("res")])]))
  lemma("rtltyping_type_function_correct", (
    $|∀ f : Rtl_function, ∀ te : \{te},
    #|rtltyping_type_function(f) == OK(te) → rtltyping_wt_function(f, te)
  ), seq([
    gens, @tactics.disch_then(h => {
      let eq = @simp.rewrite_rule(@list.List([typing]))(h)
      cminorgen_binds(5, eq, (steps, last) => {
        let sol = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(last)
        let solved = @equal.subs(@list.List([sol]), steps[2])
        let sat = cminorgen_apply("unityping_solve_sound", [solved])
        let prev = cminorgen_apply("unityping_set_list_incr", [steps[1], sat])
        let params = cminorgen_apply("unityping_set_list_sound", [steps[1], sat])
        let unique = @drule.match_mp(norepet)(steps[3])
        let entry = cminorgen_apply("rtltyping_check_successor_sound", [steps[4]])
        seq([
          rw([wt, params, unique, entry]), gens, @tactics.disch_then(at =>
            @tactics.accept_tac(cminorgen_apply("rtltyping_type_code_sound", [steps[0], at, prev]))
          ),
        ])
      })
    }),
  ]))
  // A witness for well-typedness satisfies the constraints collected by
  // the code fold and parameter checks. Solving may return another one.
  lemma("rtltyping_type_function_complete", (
    $|∀ f : Rtl_function, ∀ te : \{te},
    $|rtltyping_wt_function(f, te) → (∃ sol : \{te}, rtltyping_type_function(f) == OK(sol))
  ), seq([
    gens, @tactics.disch_then(h => {
      let fields = @bool.conjuncts_rule(@simp.rewrite_rule(@list.List([wt]))(h)).to_array()
      let init = @bool.ispec(@common.tm("(te : \{te})"), thm("unityping_satisf_initial"))
      let code = cminorgen_apply("rtltyping_type_code_complete", [fields[2], init])
      let entry = @simp.rewrite_rule(@list.List([@equal.gsym(thm("rtltyping_check_successor_spec"))]))(fields[3])
      @tactics.choose_then(first => {
        let (eq, sat) = @bool.conj_pair(first)
        let set = cminorgen_apply("unityping_set_list_complete", [sat, fields[0]])
        seq([@tactics.assume_tac(first), @tactics.choose_then(second => {
          let (eq2, sat2) = @bool.conj_pair(second)
          let solve = @bool.spec(@common.tm("Tint"), cminorgen_apply("unityping_solve_complete", [sat2]))
          @tactics.choose_then(done => seq([
            @tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.concl(done)))),
            rw([typing, eq, eq2, done, check, fields[1], entry, thm("bind")]),
          ]))(solve)
        })(set)])
      })(code)
    }),
  ]))
}

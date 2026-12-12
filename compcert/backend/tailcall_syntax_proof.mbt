// CompCert's backend/Tailcallproof.v, syntactic properties.
// The local decrease lemma combines two applications of
// is_return_measure_rec, as in the nop and move cases in Coq.

///|
fn tailcall_cases(term : String, datatype : String) -> @tactics.Tactic raise {
  @tactics.strip_assume_tac(@bool.ispec(@common.tm(term), @ind_types.cases(datatype)))
}

///|
fn prove_tailcall_syntax() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let code = "Ptree_tree[Rtl_instruction]"
  let measure = thm("tailcall_return_measure_rec")
  let returns = thm("tailcall_is_return")
  let lookup_cases = (c : String) => @tactics.thenl(
    tailcall_cases("ptree_get((pc : Positive), \{c})", "option"),
    @list.List([@tactics.all_tac, seq([
      @tactics.first_assum(h => {
        let some = @kernel.rand(@kernel.concl(h))
        let (ctor, _) = @kernel.dest_const(@kernel.rator(some))
        guard ctor == "SOME" else { raise Failure("expected an instruction lookup") }
        @tactics.strip_assume_tac(@bool.ispec(@kernel.rand(some), @ind_types.cases("rtl_instruction")))
      }),
      subst_vars(),
    ])]),
  )
  let le_suc = @int.arith_rule(@common.tm("∀ x : Num, ∀ y : Num, (SUC(x) <= SUC(y)) == (x <= y)"))
  let le_zero = @int.arith_rule(@common.tm("∀ x : Num, 0 <= x"))
  let suc_not_le_zero = @int.arith_rule(@common.tm("∀ x : Num, !(SUC(x) <= 0)"))
  let num_cases = @tactics.struct_cases_tac(@bool.ispec(@common.tm("(n' : Num)"), @nums.thm("num_CASES")))
  let bounds = () => @tactics.prove(
    @common.tm("∀ n : Num, ∀ f : \{code}, ∀ pc : Positive, tailcall_return_measure_rec(n, f, pc) <= n"),
    seq([
      @nums.induct_tac, rw([measure, le_zero]),
      gens, lookup_cases("(f : \{code})"),
      asm_rw([measure, le_zero, le_suc]),
    ]),
  )
  lemma(
    "tailcall_return_measure_bounds",
    "∀ f : \{code}, ∀ pc : Positive, tailcall_return_measure(f, pc) <= tailcall_niter",
    g => rw([thm("tailcall_return_measure"), bounds()])(g),
  )
  // Induct on n1 while keeping Coq's parameter order in the declaration.
  let incr = () => @tactics.prove(
    @common.tm("∀ n1 : Num, ∀ f : \{code}, ∀ n' : Num, ∀ pc : Positive, n1 <= n' → tailcall_return_measure_rec(n1, f, pc) <= tailcall_return_measure_rec(n', f, pc)"),
    seq([
      @nums.induct_tac, rw([measure, le_zero]),
      gens, num_cases, rw([suc_not_le_zero]),
      lookup_cases("(f : \{code})"),
      asm_rw([measure, le_suc, le_zero]), strip, meson([]),
    ]),
  )
  lemma(
    "tailcall_return_measure_rec_incr",
    "∀ f : \{code}, ∀ n1 : Num, ∀ n2 : Num, ∀ pc : Positive, n1 <= n2 → tailcall_return_measure_rec(n1, f, pc) <= tailcall_return_measure_rec(n2, f, pc)",
    g => seq([gens, @tactics.match_accept_tac(incr())])(g),
  )
  let opt_cases_in_goal : @tactics.Tactic = g => {
    let recognized = @basics.find_term(t => {
      let (head, args) = @basics.strip_comb(t)
      @kernel.is_const(head) && @kernel.dest_const(head).0 == "is_move_operation" && args.length() == 2
    }, g.1)
    @tactics.strip_assume_tac(@bool.ispec(recognized, @ind_types.cases("option")))(g)
  }
  let return_arg_cases = @tactics.first_assum(h => {
    let instr = @kernel.rand(@kernel.rand(@kernel.concl(h)))
    let (ctor, _) = @kernel.dest_const(@kernel.rator(instr))
    guard ctor == "Ireturn" else { raise Failure("expected a return") }
    @tactics.strip_assume_tac(@bool.ispec(@kernel.rand(instr), @ind_types.cases("option")))
  })
  lemma(
    "tailcall_is_return_measure_rec",
    "∀ f : Rtl_function, ∀ n : Num, ∀ n' : Num, ∀ pc : Positive, ∀ r : Positive, tailcall_is_return(n, f, pc, r) → n <= n' → tailcall_return_measure_rec(n, rtl_fn_code(f), pc) == tailcall_return_measure_rec(n', rtl_fn_code(f), pc)",
    seq([
      @tactics.gen_tac, @nums.induct_tac, rw([returns]),
      gens, num_cases, rw([suc_not_le_zero]),
      lookup_cases("rtl_fn_code((f : Rtl_function))"),
      asm_rw([returns, measure, le_suc, @nums.thm("SUC_INJ")]),
      @tactics.try_tac(opt_cases_in_goal),
      asm_rw([]),
      @tactics.try_tac(@class.cond_cases_tac),
      asm_rw([]),
      meson([]),
    ]),
  )
  lemma(
    "tailcall_return_measure_decreases",
    (
      "∀ f : Rtl_function, ∀ n : Num, ∀ pc : Positive, ∀ r : Positive, ∀ s : Positive, ∀ r' : Positive, SUC(n) <= tailcall_niter → tailcall_is_return(SUC(n), f, pc, r) → tailcall_is_return(n, f, s, r') → tailcall_return_measure_rec(SUC(n), rtl_fn_code(f), pc) == SUC(tailcall_return_measure_rec(n, rtl_fn_code(f), s)) → tailcall_return_measure(rtl_fn_code(f), s) < tailcall_return_measure(rtl_fn_code(f), pc)",
    ),
    seq([
      rw([thm("tailcall_return_measure")]), strip,
      meson([
        thm("tailcall_is_return_measure_rec"),
        @int.arith_rule(@common.tm("∀ n : Num, ∀ k : Num, SUC(n) <= k → n <= k")),
        @int.arith_rule(@common.tm("∀ n : Num, n < SUC(n)")),
      ]),
    ]),
  )
  let spec_rules = @bool.conjuncts_rule(thm("tailcall_is_return_spec_rules")).to_array()
  let pred_le = @int.arith_rule(@common.tm(
    "∀ n : Num, ∀ k : Num, SUC(n) <= k → n <= k",
  ))
  let recognize_move = @tactics.try_tac(@tactics.first_assum(h =>
    @tactics.strip_assume_tac(@drule.match_mp(thm("is_move_operation_correct"))(h)),
  ))
  let finish_return = (index : Int) => @tactics.first_assum(h =>
    @tactics.match_accept_tac(@drule.match_mp(spec_rules[index])(h)),
  )
  let finish_chain : @tactics.Tactic = g => {
    let (_, goal_args) = @basics.strip_comb(g.1)
    let at = goal_args.to_array()
    let f = at[0]
    let pc = at[1]
    let rret = at[2]
    @tactics.first_assum(code_eq => {
      let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(code_eq))
      guard tailcall_head("ptree_get", lhs) && tailcall_head("SOME", rhs) else {
        raise Failure("expected a code lookup")
      }
      let (_, lookup_args) = @basics.strip_comb(lhs)
      guard @basics.aconv(lookup_args.to_array()[0], pc) else {
        raise Failure("expected the current instruction")
      }
      let instr = @kernel.rand(rhs)
      let index = if tailcall_head("Inop", instr) { 2 } else { 3 }
      tailcall_assume_head("tailcall_is_return", rec_ok => {
        let (_, args) = @basics.strip_comb(@kernel.concl(rec_ok))
        let rec_args = args.to_array()
        let n = rec_args[0]
        let s = rec_args[2]
        let r = rec_args[3]
        let succ = @kernel.mk_comb(@common.tm("SUC"), n)
        let parent = @basics.list_mk_comb(
          @common.tm("tailcall_is_return"), @list.List([succ, f, pc, rret]),
        )
        let unfold = @simp.rewrite_conv(@list.List([
          returns, code_eq, thm("is_move_operation"),
        ]))(parent)
        let parent_ok = @kernel.eq_mp(@equal.sym(unfold), rec_ok)
        let start = @basics.list_mk_comb(
          @common.tm("tailcall_return_measure_rec"),
          @list.List([succ, lookup_args.to_array()[1], pc]),
        )
        let measure_eq = @simp.rewrite_conv(@list.List([measure, code_eq]))(start)
        @tactics.first_assum(bound => {
          let enough = @drule.match_mp(pred_le)(bound)
          let descent = @bool.ispecl(
            @list.List([f, n, pc, rret, s, r]), thm("tailcall_return_measure_decreases"),
          )
          let mut shorter = descent
          for proof in [bound, parent_ok, rec_ok, measure_eq] {
            shorter = @drule.match_mp(shorter)(proof)
          }
          @tactics.first_assum(ih => {
            let child = @drule.match_mp(@drule.match_mp(ih)(rec_ok))(enough)
            let premises = @bool.conj(code_eq, @bool.conj(child, shorter))
            @tactics.match_accept_tac(@drule.match_mp(spec_rules[index])(premises))
          })
        })
      })
    })(g)
  }
  lemma(
    "tailcall_is_return_charact",
    "∀ f : Rtl_function, ∀ n : Num, ∀ pc : Positive, ∀ rret : Positive, tailcall_is_return(n, f, pc, rret) → n <= tailcall_niter → tailcall_is_return_spec(f, pc, rret)",
    seq([
      @tactics.gen_tac, @nums.induct_tac, rw([returns]),
      gens, lookup_cases("rtl_fn_code((f : Rtl_function))"),
      asm_rw([]),
      @tactics.try_tac(opt_cases_in_goal),
      @tactics.try_tac(return_arg_cases),
      asm_rw([]),
      @tactics.try_tac(@class.cond_cases_tac),
      asm_rw([]), strip, recognize_move, subst_vars(),
      @tactics.first(@list.List([finish_return(0), finish_return(1), finish_chain])),
    ]),
  )
  let instr_rules = @bool.conjuncts_rule(thm("tailcall_transf_instr_spec_rules")).to_array()
  lemma(
    "tailcall_transf_instr_charact",
    "∀ f : Rtl_function, ∀ pc : Positive, ∀ instr : Rtl_instruction, rtl_fn_stacksize(f) == int_of_num(0) → tailcall_transf_instr_spec(f, instr, tailcall_transf_instr(f, pc, instr))",
    seq([
      gens, cases_on("instr", "Rtl_instruction", "rtl_instruction"),
      rw([thm("tailcall_transf_instr"), instr_rules[1]]),
      @class.cond_cases_tac, asm_rw([instr_rules[1]]), strip,
      meson([instr_rules[0], thm("tailcall_is_return_charact"), @int.arith_rule(@common.tm("∀ n : Num, n <= n"))]),
    ]),
  )
  lemma(
    "tailcall_transf_instr_lookup",
    "∀ f : Rtl_function, ∀ pc : Positive, ∀ i : Rtl_instruction, ptree_get(pc, rtl_fn_code(f)) == SOME(i) → (∃ j : Rtl_instruction, ptree_get(pc, rtl_fn_code(tailcall_transf_function(f))) == SOME(j) && tailcall_transf_instr_spec(f, i, j))",
    seq([
      gens, @tactics.disch_tac,
      rw([thm("tailcall_transf_function")]), @class.cond_cases_tac,
      asm_rw([thm("rtl_transf_function"), thm("rtl_fn_code"), thm("ptree_gmap"), thm("option_map")]),
      rw([@ind_types.injectivity("option")]),
      meson([thm("tailcall_transf_instr_charact"), instr_rules[1]]),
    ]),
  )
}

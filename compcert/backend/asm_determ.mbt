// CompCert's riscV/Asm.v (v3.18), determinacy. The local proofs for
// individual external arguments and pairs are Coq's assertions A and B.
// list_forall2_right_unique supplies its assertion C. The step proof
// follows Coq's inversion of the two rules and its Equalities tactic.

///|
fn asm_invert(name : String, rules : Array[@kernel.Thm]) -> @tactics.Tactic {
  @tactics.disch_then(h => seq([
    @tactics.strip_assume_tac(
      @simp.rewrite_rule(@list.List(rules))(
        @simp.once_rewrite_rule(@list.List([thm(name + "_cases")]))(h),
      ),
    ),
    subst_vars(),
  ]))
}

///|
fn asm_align_equalities(rules : Array[@kernel.Thm]) -> @tactics.Tactic {
  let align = @tactics.first_x_assum(h1 => @tactics.first_assum(h2 => {
    let (l1, r1) = @kernel.dest_eq(@kernel.concl(h1))
    let (l2, r2) = @kernel.dest_eq(@kernel.concl(h2))
    if !@basics.aconv(l1, l2) || @basics.aconv(r1, r2) {
      return @tactics.no_tac
    }
    seq([
      @tactics.strip_assume_tac(
        @simp.rewrite_rule(@list.List(rules))(@kernel.trans(@equal.sym(h1), h2)),
      ),
      subst_vars(),
    ])
  }))
  @tactics.repeat_tac(align)
}

///|
fn asm_compare_derivations(
  rule : @kernel.Thm,
  consume : (@kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic {
  @tactics.first_assum(h1 => {
    let other = @drule.match_mp(rule)(h1)
    @tactics.first_assum(h2 => {
      if @basics.aconv(@kernel.concl(h1), @kernel.concl(h2)) {
        return @tactics.no_tac
      }
      consume(@drule.match_mp(other)(h2))
    })
  })
}

///|
fn prove_asm_extcall_arguments() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let env = "∀ rs : Asm_regset, ∀ m : Mem, "
  let loc = [@ind_types.distinctness("loc"), @ind_types.injectivity("loc")]
  let arg = @tactics.prove(
    @common.tm(env + "∀ l : Loc, ∀ v1 : Val, ∀ v2 : Val, asm_extcall_arg(rs, m, l, v1) → asm_extcall_arg(rs, m, l, v2) → v2 == v1"),
    seq([
      gens, asm_invert("asm_extcall_arg", loc), asm_invert("asm_extcall_arg", loc),
      asm_align_equalities([@ind_types.injectivity("option")]), rw([]),
    ]),
  )
  let rpair = [@ind_types.distinctness("rpair"), @ind_types.injectivity("rpair")]
  let pair = @tactics.prove(
    @common.tm(env + "∀ p : Rpair[Loc], ∀ v1 : Val, asm_extcall_arg_pair(rs, m, p, v1) → (∀ v2 : Val, asm_extcall_arg_pair(rs, m, p, v2) → v2 == v1)"),
    seq([
      gens, asm_invert("asm_extcall_arg_pair", rpair), gens, asm_invert("asm_extcall_arg_pair", rpair),
      @meson.asm_meson_tac(@list.List([arg])),
    ]),
  )
  lemma(
    "asm_extcall_arguments_determ",
    env + "∀ sg : Signature, ∀ args1 : List[Val], ∀ args2 : List[Val], " +
      "asm_extcall_arguments(rs, m, sg, args1) → asm_extcall_arguments(rs, m, sg, args2) → args1 == args2",
    g => {
      let params = [@common.tm("(rs : Asm_regset)"), @common.tm("(m : Mem)")]
      let at = @bool.ispec(
        @common.tm("asm_extcall_arg_pair((rs : Asm_regset), (m : Mem))"),
        thm("list_forall2_right_unique"),
      )
      seq([
        @tactics.x_gen_tac(params[0]), @tactics.x_gen_tac(params[1]),
        rw([thm("asm_extcall_arguments")]),
        @meson.meson_tac(@list.List([@bool.mp(at, @bool.specl(@list.List(params), pair))])),
      ])(g)
    },
  )
}

///|
fn prove_asm_semantics() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let states = [@ind_types.injectivity("asm_state")]
  let align = asm_align_equalities([
    @ind_types.injectivity("val"), @ind_types.distinctness("val"),
    @ind_types.injectivity("option"), @ind_types.injectivity("fundef"),
    @ind_types.distinctness("fundef"), @ind_types.injectivity("asm_instruction"),
    @ind_types.injectivity("asm_outcome"), @ind_types.distinctness("asm_outcome"),
  ])
  let step = asm_invert("asm_step", states)
  let stuck = @tactics.prove(
    @common.tm((
      #|∀ ge : Asm_genv, ∀ f : Asm_function, ∀ rs : Asm_regset, ∀ m : Mem,
      #|∀ ef : External_function, ∀ args : List[Builtin_arg[Asm_preg]], ∀ res : Builtin_res[Asm_preg],
      #|asm_exec_instr(ge, f, Asm_Pbuiltin(ef, args, res), rs, m) == Asm_Stuck
    )),
    rw([
      thm("asm_exec_instr"), thm("asm_exec_word"), thm("asm_exec_long"), thm("asm_exec_jump"),
      thm("asm_exec_memory"), thm("asm_exec_single"), thm("asm_exec_double"), thm("asm_exec_pseudo"),
    ]),
  )
  let reject_builtin = @tactics.first_x_assum(h => {
    let (l, _) = @kernel.dest_eq(@kernel.concl(h))
    let (head, args) = @basics.strip_comb(l)
    if @kernel.dest_const(head).0 != "asm_exec_instr" {
      return @tactics.no_tac
    }
    let (instr, _) = @basics.strip_comb(args.to_array()[2])
    if @kernel.dest_const(instr).0 != "Asm_Pbuiltin" {
      return @tactics.no_tac
    }
    @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List([
      stuck, @ind_types.distinctness("asm_outcome"),
    ]))(h))
  })
  let same_args = name => asm_compare_derivations(thm(name), h => seq([
    @tactics.assume_tac(h), subst_vars(),
  ]))
  let external_determ = thm("external_call_determ")
  let external = @tactics.thenl(@tactics.conj_tac, @list.List([
    asm_compare_derivations(external_determ, h => @tactics.accept_tac(@bool.conjunct1(h))),
    @tactics.disch_then(eq => asm_compare_derivations(external_determ, h => {
      let results = @bool.conjunct2(h)
      let e = @basics.dest_imp(@kernel.concl(results)).0
      let same = if @basics.aconv(e, @kernel.concl(eq)) { eq } else { @equal.sym(eq) }
      seq([@tactics.strip_assume_tac(@bool.mp(results, same)), subst_vars(), rw([])])
    })),
  ]))
  let initial = asm_invert("asm_initial_state", states)
  let final_state = asm_invert("asm_final_state", states)
  let semantics = [
    thm("smallstep_determinate"), thm("smallstep_single_events"), thm("smallstep_nostep"),
    thm("asm_semantics"), thm("smallstep_semantics"), thm("smallstep_semantics_gen"),
    thm("smallstep_run"), thm("smallstep_step"), thm("smallstep_globalenv"),
    thm("smallstep_symbolenv"), thm("smallstep_initial_state"), thm("smallstep_final_state"),
  ]
  let nil_matches = @bool.conjunct1(thm("match_traces_rules"))
  lemma(
    "asm_semantics_determinate",
    "∀ p : Asm_program, smallstep_determinate(asm_semantics(p))",
    seq([
      gens, rw(semantics),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
        seq([
          gens, step, step, align,
          @tactics.try_tac(reject_builtin),
          @tactics.try_tac(same_args("eval_builtin_args_determ")),
          @tactics.try_tac(same_args("asm_extcall_arguments_determ")),
          rw([nil_matches]),
          external,
        ]),
        seq([
          gens, step, rw([@lists.thm("LENGTH"), @calc_num.num_reduce_conv(@common.tm("0 <= 1"))]),
          @tactics.first_assum(h => @tactics.accept_tac(@drule.match_mp(thm("external_call_trace_length"))(h))),
        ]),
        seq([gens, initial, initial, align, rw([])]),
        seq([
          gens, final_state, gens, step, align,
          @tactics.first_assum(h => @tactics.accept_tac(
            @simp.rewrite_rule(@list.List([
              thm("vnullptr"), thm("archi_ptr64"), @ind_types.distinctness("val"),
            ]))(@equal.sym(h)),
          )),
        ]),
        seq([gens, final_state, final_state, align, rw([])]),
      ])),
    ]),
  )
}

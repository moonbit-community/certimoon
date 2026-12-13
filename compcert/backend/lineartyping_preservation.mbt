// CompCert v3.18, backend/Lineartyping.v, preservation by execution.
// See lineartyping.mbt. A successful Omove evaluation has exactly one
// argument. For a tail call, size_arguments rules out the stack slots
// whose contents would otherwise be lost by return_regs.

///|
fn prove_lineartyping_execution() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let typed = thm("lineartyping_wt_locset")
  let read = (kind : String, params : String, location : String, ty : String) =>
    lemma("lineartyping_wt_read_" + kind, "∀ rs : Linear_locset, " + params +
      "lineartyping_wt_locset(rs) → val_has_type(rs(\{location}), \{ty})",
      seq([rw([typed]), gens, @tactics.disch_then(h =>
        rw([@simp.rewrite_rule(@list.List([thm("loc_type")]))(@bool.spec(tm(location), h))]))]))
  read("reg", "∀ r : Mreg, ", "R(r)", "mreg_type(r)")
  read("slot", "∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ, ", "S(sl, ofs, ty)", "ty")
  let move_rules = [thm("ltl_reglist"), @lists.thm("MAP"), thm("eval_operation"), thm("eval_operation_with_symbols"),
    @ind_types.distinctness("option"), @ind_types.injectivity("option")]
  let sub = thm("has_subtype")
  lemma("lineartyping_wt_exec_op", (
    #|∀ ge : Linear_genv, ∀ sp : Val, ∀ op : Operation, ∀ args : List[Mreg], ∀ res : Mreg,
    #|∀ m : Mem, ∀ v : Val, ∀ rs : Linear_locset, ∀ f : Linear_function,
    #|lineartyping_wt_instr(f, Linear_Lop(op, args, res)) →
    #|eval_operation(ge, sp, op, ltl_reglist(rs, args), m) == SOME(v) →
    #|lineartyping_wt_locset(rs) → val_has_type(v, mreg_type(res))
  ), seq([
    gens, rw([thm("lineartyping_wt_instr"), thm("is_move_operation")]),
    @tactics.thenl(@class.asm_cases_tac(tm("(op : Operation) == Omove")), @list.List([
      seq([
        subst_vars(), cases_on("args", "List[Mreg]", "list"), rw(move_rules),
        cases_on("a1", "List[Mreg]", "list"), rw(move_rules),
        op_meson([sub, thm("lineartyping_wt_read_reg")]),
      ]),
      seq([kildall_asm_rw([]), op_meson([sub, thm("type_of_operation_sound")])]),
    ])),
  ]))
  lemma("lineartyping_wt_load", (
    #|∀ chunk : Memory_chunk, ∀ m : Mem, ∀ addr : Val, ∀ v : Val, ∀ dst : Mreg,
    #|subtype(type_of_chunk(chunk), mreg_type(dst)) → mem_loadv(chunk, m, addr) == SOME(v) →
    #|val_has_type(v, mreg_type(dst))
  ), op_meson([sub, cmty_load_type()]))
  let agree = thm("agree_callee_save")
  let symmetry = @tactics.prove(tm((
    #|∀ a : Locmap_t, ∀ b : Locmap_t, agree_callee_save(a, b) → agree_callee_save(b, a)
  )), seq([rw([agree]), op_meson([])]))
  let args = thm("lineartyping_agree_outgoing_arguments")
  let undef = thm("lineartyping_outgoing_undef")
  let regs = "∀ rs : Linear_locset, ∀ parent : Linear_locset, "
  lemma("lineartyping_tailcall_arguments", "∀ sg : Signature, " + regs + (
    #|size_arguments(sg) == int_of_num(0) → lineartyping_agree_outgoing_arguments(sg, rs, parent)
  ), seq([
    gens, rw([args]), @tactics.disch_then(h => {
      let possible = @simp.rewrite_rule(@list.List([thm("tailcall_possible")]))(
        @drule.match_mp(thm("zero_size_arguments_tailcall_possible"))(h))
      seq([gens, @tactics.mp_tac(@bool.spec(tm("S(Outgoing, (ofs : Int), (ty : Typ))"), possible)), rw([]), op_meson([])])
    }),
  ]))
  lemma("lineartyping_return_agree", regs + (
    #|agree_callee_save(ltl_return_regs(parent, rs), parent) && lineartyping_outgoing_undef(ltl_return_regs(parent, rs))
  ), seq([gens, @tactics.thenl(@tactics.conj_tac, @list.List([
    op_meson([symmetry, thm("allocation_return_regs_agree_callee_save")]),
    rw([undef, thm("ltl_return_regs")]),
  ]))]))
  let result = "locmap_setpair(loc_result(sg), v, ltl_undef_caller_save_regs(rs))"
  lemma("lineartyping_external_agree", "∀ sg : Signature, ∀ v : Val, " + regs + (
    $|agree_callee_save(rs, parent) → agree_callee_save(\{result}, parent) && lineartyping_outgoing_undef(\{result})
  ), seq([
    gens, @tactics.disch_tac, @tactics.thenl(@tactics.conj_tac, @list.List([
      op_meson([symmetry, thm("allocation_external_call_agree")]),
      seq([
        rw([undef]), gens, kildall_split("proj_sig_res((sg : Signature))", "typ"),
        kildall_asm_rw([thm("loc_result"), thm("archi_ptr64"), thm("locmap_setpair"),
          thm("locmap_set"), thm("loc_diff"), thm("ltl_undef_caller_save_regs"), @ind_types.distinctness("loc")]),
      ]),
    ])),
  ]))
}

///|
// Generalize the environment for induction on linear_step. Only the
// call and tail-call cases use the typing hypothesis on global lookup.
fn prove_lineartyping_preservation() -> Unit raise {
  let lookup = (
    #|(∀ ros : Sum[Mreg, Positive], ∀ rs : Linear_locset, ∀ fd : Linear_fundef,
    #|  linear_find_function(ge, ros, rs) == SOME(fd) → lineartyping_wt_fundef(fd))
  )
  let rules = [
    "lineartyping_wt_state", "lineartyping_wt_callstack_cons", "lineartyping_wt_code_cons",
    "lineartyping_wt_fundef",
  ].map(thm)
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let setup = (extra : Array[@kernel.Thm]) => seq([
    rw(rules + extra), gens, @tactics.repeat_tac(@tactics.disch_then(@tactics.strip_assume_tac)),
    subst_vars(), kildall_asm_rw([]),
  ])
  let instr = thm("lineartyping_wt_instr")
  let undef = thm("lineartyping_wt_undef_regs")
  let write = thm("lineartyping_wt_setreg")
  let label = thm("lineartyping_wt_find_label")
  let ret = [thm("lineartyping_wt_parent_locset"), thm("lineartyping_wt_return_regs"),
    thm("lineartyping_return_agree")]
  let finish = (facts : Array[@kernel.Thm]) => seq([setup([instr]), op_meson(facts)])
  let plain = finish([undef])
  let branch = finish([undef, label])
  // Cases follow the order of linear_step_rules. Preserve the Lop
  // check intact to apply the lemma covering moves and other operations.
  let cases = [
    finish([write, undef, thm("has_subtype"), thm("lineartyping_wt_read_slot")]),
    finish([thm("lineartyping_wt_setstack"), undef]),
    seq([setup([]), op_meson([write, undef, thm("lineartyping_wt_exec_op")])]),
    finish([write, undef, thm("lineartyping_wt_load")]),
    plain,
    seq([setup([instr, thm("linear_parent_locset"), thm("agree_callee_save"),
      thm("lineartyping_agree_outgoing_arguments")]), op_meson([])]),
    finish(ret + [thm("lineartyping_tailcall_arguments")]),
    finish([thm("lineartyping_wt_setres"), undef, thm("external_call_well_typed")]),
    plain, branch, branch, plain, branch,
    finish(ret),
    finish([undef, thm("lineartyping_wt_call_regs"), thm("lineartyping_wt_function")]),
    finish([thm("external_call_well_typed"), thm("lineartyping_wt_undef_caller_save_regs"),
      thm("lineartyping_wt_setpair"), thm("lineartyping_external_agree")]),
    plain,
  ]
  let checked : Array[@tactics.Tactic] = []
  for i, tac in cases {
    checked.push(stage("Linear step \{i}", tac))
  }
  let states = "∀ st : Linear_state, ∀ t : List[Event], ∀ st' : Linear_state, "
  let preserves = " → lineartyping_wt_state(st) → lineartyping_wt_state(st')"
  lemma("lineartyping_step_type_preservation_gen", "∀ ge : Linear_genv, " + states +
    "linear_step(ge, st, t, st') → " + lookup + preserves, seq([
      @tactics.match_mp_tac(thm("linear_step_induct")),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(checked)),
    ]))
  let ctx = "∀ p : Linear_program, lineartyping_wt_program(p) → "
  lemma("lineartyping_step_type_preservation", ctx + "(" + states +
    "linear_step(genv_globalenv(p), st, t, st')" + preserves + ")", seq([
      @tactics.gen_tac, @tactics.disch_then(wt => seq([
        gens, @tactics.disch_then(step =>
          @tactics.accept_tac(cminorgen_apply("lineartyping_step_type_preservation_gen", [
            step, @drule.match_mp(thm("lineartyping_wt_find_function"))(wt),
          ]))),
      ])),
    ]))
  lemma("lineartyping_star_type_preservation", ctx + "(" + states +
    "smallstep_star(linear_step, genv_globalenv(p), st, t, st')" + preserves + ")", seq([
      @tactics.gen_tac, @tactics.disch_then(wt => seq([
        @tactics.match_mp_tac(thm("smallstep_star_induct_fixed")),
        op_meson([@drule.match_mp(thm("lineartyping_step_type_preservation"))(wt)]),
      ])),
    ]))
}

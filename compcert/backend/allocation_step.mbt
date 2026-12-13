// CompCert v3.18, backend/Allocproof.v, step_simulation.
// See allocation.mbt for the license. The state relation already
// supplies the typing facts used by each case. Invert the RTL step,
// the matching states and then the shape of each instruction block.
// Seven split-word shapes require archi_splitlong and are impossible
// on RV64, including the case requiring addressing_not_long.

///|
let allocation_diagram : String = allocation_context + (
  #|(∀ s1 : Rtl_state, ∀ t : List[Event], ∀ s2 : Rtl_state,
  #|  rtl_step(genv_globalenv(p), s1, t, s2) →
  #|  (∀ t1 : Ltl_state, allocation_match_states(ra, genv_globalenv(tp), s1, t1) →
  #|    (∃ t2 : Ltl_state, smallstep_plus(ltl_step, genv_globalenv(tp), t1, t, t2) &&
  #|      allocation_match_states(ra, genv_globalenv(tp), s2, t2))))
)

///|
// Decompose option binds and checks, preserving the intermediate
// equation sets and the order of the tracked move lists.
fn allocation_unpack_transfer() -> @tactics.Tactic raise {
  let guard_ok = @tactics.prove(@common.tm((
    #|∀ b : Bool, ∀ x : Option[Allocation_eqs], ∀ e : Allocation_eqs,
    #|((if b { x } else { NONE }) == SOME(e)) == (b && x == SOME(e))
  )), seq([
    @tactics.repeat_tac(@tactics.gen_tac), @class.cond_cases_tac,
    @simp.asm_rewrite_tac(@list.List([@ind_types.distinctness("option")])),
  ]))
  let reduce = @simp.rewrite_rule(@list.List([
    thm("allocation_transfer_aux"), thm("allocation_bind_equations_ok"), guard_ok,
  ]))
  g => {
    let aux = cminorgen_fact(g, "allocation_transfer_aux")
    @tactics.strip_assume_tac(reduce(aux))(g)
  }
}

///|
fn allocation_step_cases() -> @tactics.Tactic raise {
  let instr = cminorgen_invert("allocation_expand_block_shape", [
    @ind_types.distinctness("rtl_instruction"), @ind_types.injectivity("rtl_instruction"),
    thm("archi_splitlong"), thm("archi_ptr64"),
  ])
  let unpack = allocation_unpack_transfer()
  let shape : @tactics.Tactic = g => {
    let code = cminorgen_fact(g, "ptree_get") catch { _ => return @tactics.all_tac(g) }
    let result = cminorgen_apply("allocation_invert_code", [
      cminorgen_fact(g, "rtltyping_wt_function"), code, cminorgen_fact(g, "allocation_transfer"),
    ])
    seq([@tactics.strip_assume_tac(result), instr, unpack])(g)
  }
  seq([
    @tactics.repeat_tac(@tactics.strip_tac),
    cminorgen_invert("rtl_step", []),
    cminorgen_invert("allocation_match_states", [
      @ind_types.distinctness("rtl_state"), @ind_types.injectivity("rtl_state"),
    ]),
    shape,
  ])
}

// Replay dependencies before the backend declarations. A conditional
// session and a full kernel replay each require a fresh process.

///|
let loaded : Ref[Bool] = Ref::{ val: false }

///|
pub fn build() -> Unit raise {
  if loaded.val {
    return
  }
  loaded.val = true
  @cfrontend.build()
  @theory.begin_theory("CompCertBackend")
  define_registers()
  prove_registers()
  define_op_syntax()
  define_op_evaluation()
  define_op_types()
  define_op_globalenvs()
  prove_op_globalenvs()
  define_op_properties()
  prove_op_is_move_operation()
  prove_op()
  prove_op_typing()
  prove_op_memory_and_stack()
  prove_op_inject()
  prove_operation_inj()
  prove_op_inject_instances()
  define_machregs()
  define_machregs_constraints()
  prove_machregs()
  define_locations()
  prove_locations()
  define_locmap()
  prove_locmap()
  define_conventions1()
  define_conventions()
  define_stacklayout()
  define_ltl()
  define_ltl_states()
  define_ltl_step()
  define_ltl_semantics()
  define_ltl_successors()
  define_linear()
  define_linear_states()
  define_linear_step()
  define_linear_semantics()
  define_mach()
  define_mach_states()
  define_mach_step()
  define_mach_semantics()
  define_mach_leaf()
  define_asm()
  define_asm_regset()
  define_asm_symbol_halves()
  prove_asm_symbol_halves()
  define_asm_exec()
  define_asm_exec_instr()
  define_asm_calling_convention()
  define_asm_step()
  define_asm_semantics()
  prove_asm_extcall_arguments()
  prove_asm_semantics()
  define_asm_data_preg()
  define_rtl()
  define_rtl_final()
  define_rtl_initial()
  define_rtl_step()
  define_rtl_semantics()
  prove_rtl_receptive()
  define_renumber()
  define_renumberproof()
  prove_renumberproof()
  prove_renumber_nodes()
  define_renumber_states()
  prove_renumber_states()
  prove_renumber_globalenvs()
  define_renumber_state_map()
  prove_renumber_state_map()
  prove_renumber_step()
  prove_renumber_program_correct()
  define_tailcall()
  define_tailcall_syntax_spec()
  prove_tailcall_syntax()
  prove_tailcall_regs()
  define_tailcall_match_prog()
  prove_tailcall_globalenvs()
  define_tailcall_states()
  prove_tailcall_step()
  prove_tailcall_program_correct()
  define_cleanuplabels()
  define_cleanuplabels_proof()
  prove_cleanuplabels_globalenvs()
  prove_cleanuplabels_branches()
  prove_cleanuplabels_labels()
  define_cleanuplabels_states()
  prove_cleanuplabels_parent_locset()
  prove_cleanuplabels_step()
  prove_cleanuplabels_program_correct()
  define_cminorsel_syntax()
  define_cminorsel_states()
  define_cminorsel_evaluation()
  define_cminorsel_control()
  define_cminorsel_step()
  define_cminorsel_semantics()
  define_cminorsel_lifting()
  define_csharpminor_syntax()
  define_csharpminor_states()
  define_csharpminor_control()
  define_csharpminor_variables()
  define_csharpminor_evaluation()
  define_csharpminor_step()
  define_csharpminor_semantics()
}

///|
pub fn load() -> Unit {
  build() catch { e => abort(e.to_string()) }
}

///|
pub fn verify() -> Int raise {
  // cfrontend.verify audits the LGPL packages and rejects conditional sessions.
  let dependencies = @cfrontend.verify()
  build()
  for name, th in thms {
    if !@kernel.hyp(th).is_empty() {
      raise Failure("compcert/backend: full replay left hypotheses: " + name)
    }
  }
  @testkit.check_axioms()
  dependencies + thms.length()
}

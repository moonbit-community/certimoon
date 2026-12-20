// CompCert's common/, ported to HOL Light on top of lib/ (compcert/PLAN.md,
// phases 2 and 3): the definitions and lemmas, in the order of CompCert's
// dependencies.

///|
let loaded : Ref[Bool] = Ref::{ val: false }

///|
/// Load lib/ and then this port's definitions and lemmas (once).
pub fn load() -> Unit {
  if loaded.val {
    return
  }
  loaded.val = true
  build_common() catch {
    e => {
      println("compcert/common: " + e.to_string())
      abort(e.to_string())
    }
  }
}

///|
/// Build the port once: like `load`, but a failure is raised rather than
/// aborting.
pub fn build() -> Unit raise {
  if loaded.val {
    return
  }
  loaded.val = true
  build_common()
}

///|
/// Full verification, in a fresh process: no theory is fast-loaded from its
/// `.holi` interface; load lib/ and the port, require closed theorems, and
/// audit axioms. Returns the number of lemmas and definitions of both.
pub fn verify() -> Int raise {
  @holi.prove_from_scratch()
  load()
  for name in @lib.names() {
    if !@kernel.hyp(@lib.thm(name)).is_empty() {
      raise Failure("compcert/common: verification left hypotheses: " + name)
    }
  }
  for name in names() {
    if !@kernel.hyp(thm(name)).is_empty() {
      raise Failure("compcert/common: verification left hypotheses: " + name)
    }
  }
  @holi.require_no_trusted("compcert/common")
  @testkit.check_axioms()
  @lib.names().length() + names().length()
}

///|
fn build_common() -> Unit raise {
  @lib.build()
  @rstc.load()
  port.load(interface_aliases, prove_package)
}

///|
fn prove_package() -> Unit raise {
  define_archi()
  prove_archi()
  define_ast()
  prove_ast()
  define_ast_programs()
  prove_ast_programs()
  define_ast_external()
  prove_ast_external()
  define_values()
  prove_values()
  define_values_lessdef()
  prove_values_lessdef()
  define_values_inject()
  prove_values_inject()
  prove_values_pointer_comparisons()
  define_switch()
  define_memdata()
  define_memdata_decode_encode()
  define_memdata_shapes()
  define_memdata_inject()
  prove_memdata()
  prove_memdata_shapes()
  prove_memdata_inject()
  define_builtins()
  prove_builtins_lookup()
  prove_builtins_args()
  prove_builtins_sem()
  define_memtype()
  prove_memtype()
  define_memory()
  prove_memory()
  define_linking()
  prove_linking()
  define_linking_instances()
  prove_linking_instances()
  define_linking_match()
  prove_linking_match()
  prove_linking_partial()
  define_globalenvs()
  prove_globalenvs()
  define_genv_lookup()
  prove_genv_lookup()
  prove_genv_defmap()
  prove_genv_symbol_inversion()
  define_senv()
  prove_senv()
  define_genv_match()
  prove_genv_match()
  define_genv_init()
  prove_genv_init()
  prove_genv_init_match()
  prove_genv_init_properties()
  prove_genv_init_preservation()
  prove_genv_init_freshness()
  prove_genv_init_inject()
  define_genv_init_conditions()
  prove_genv_init_conditions()
  prove_genv_init_exists()
  prove_genv_init_inversion()
  define_genv_init_reads()
  prove_genv_init_reads()
  prove_genv_init_typed_reads()
  define_genv_initialized()
  prove_genv_initialized()
  define_events()
  prove_events()
  define_event_observation()
  prove_event_observation()
  define_events_builtin_args()
  prove_events_builtin_args()
  prove_events_builtin_args_determ()
  prove_events_builtin_args_lessdef()
  define_extcall_contract()
  prove_extcall_contract()
  define_external_calls()
  prove_external_calls()
  prove_external_call_properties()
  prove_events_receptive()
  prove_external_call_types()
  prove_external_call_memory()
  prove_events_determinism()
  prove_event_extends_operations()
  prove_external_call_extends()
  prove_event_symbol_injections()
  prove_event_inject_operations()
  prove_event_heap_injections()
  prove_event_memcpy_inject()
  prove_event_pure_injections()
  prove_external_call_spec()
  prove_external_call_components()
  define_smallstep_closures()
  prove_smallstep_closures()
  define_smallstep_semantics()
  define_smallstep_determinate()
  prove_smallstep_simulations()
  define_smallstep_history()
  prove_smallstep_history()
  define_switch_tree()
  define_switch_validate()
  prove_switch_splits()
  prove_switch_jumptable()
  prove_switch_validate()
  prove_smallstep_run_induction()
  prove_smallstep_sequences()
  prove_smallstep_composition()
  define_unityping()
  prove_unityping_satisf()
  prove_unityping_set()
  prove_unityping_set_list()
  prove_unityping_move()
  prove_unityping_solve_rec()
  prove_unityping_progress()
  prove_unityping_round()
  prove_unityping_recursion()
  prove_unityping_solve()
  define_smallstep_eventually()
  prove_smallstep_eventually()
  define_smallstep_eventually_run()
  prove_smallstep_forward_eventually()
  prove_smallstep_eventually_diagrams()
  define_massert()
  define_sepconj()
  prove_separation_laws()
  define_sep_range()
  define_sep_contains()
  prove_sep_range()
  prove_sep_contains()
  define_minjection()
  prove_separation_parallel()
  define_separation_global()
  prove_separation_global()
}

///|
/// Prove this package and check its interface and aliases in a fresh process.
pub fn check_interface() -> Unit raise {
  port.check(interface_aliases, load)
}

// A separation logic for WebAssembly programs on linear memory, on top of
// package wasm's semantics (the WasmCert-Isabelle port). Every rule is a
// theorem proved from the reduction relation; nothing is assumed.

///|
let loaded : Ref[Bool] = Ref::{ val: false, }

///|
/// Whether load() is running: the theorems it records are the listing.
let in_load : Ref[Bool] = Ref::{ val: false, }

///|
/// Load the logic's definitions and lemmas (once), after package wasm's
/// facts about reduction.
pub fn load() -> Unit {
  if loaded.val {
    return
  }
  loaded.val = true
  build_logic() catch {
    e => {
      let msg = match e {
        Failure(m) => m
        _ => e.to_string()
      }
      // abort's message does not reach the test output on every target
      println("certimoon/logic: loading failed: " + msg)
      abort("certimoon/logic: loading failed: " + msg)
    }
  }
}

///|
fn build_logic() -> Unit raise {
  @wasm.build()
  if @theory.fast_load.val &&
    logic_store.try_fast_load(() => restore_meta_into(
      logic_store,
      interface_meta,
      entries,
      curry_rules,
      curry_specs,
    )) {
    return
  }
  logic_store.mark_proof_start()
  @theory.begin_theory("WasmLogic")
  active_store.val = logic_store
  in_load.val = true
  {
    defer {
      in_load.val = false
      @theory.end_theory()
    }
    section("Lists and words (facts.mbt)")
    prove_list_facts()
    prove_word_facts()
    section("Heaps and separating conjunction (heap.mbt)")
    define_heap()
    prove_heap()
    section("Loads and stores against points-to (memory.mbt)")
    prove_memory()
    prove_pts_split()
    section("Triples (triple.mbt)")
    define_triples()
    prove_triples()
    section("Sequencing (seq.mbt)")
    prove_sequencing()
    section("Lemmas for the instruction rules (rules.mbt)")
    prove_rule_lemmas()
    section("Triples with labels, br (labels.mbt)")
    define_labels()
    prove_labels()
    section("Steps of a label, blocks and loops (block.mbt, loop.mbt)")
    prove_label_steps()
    prove_br_facts()
    prove_label_safe()
    prove_block_rule()
    prove_loop_rule()
    section("More structural rules with labels (labels.mbt)")
    prove_label_extras()
    section("Instruction rules (rules.mbt)")
    prove_rules()
    prove_simd_rules()
    section("Globals (globals.mbt)")
    prove_global_rules()
    section("Memory size (memsize.mbt)")
    prove_memory_size_rules()
    section("Locals (locals.mbt)")
    prove_local_rules()
    section("Conditionals (conditionals.mbt)")
    prove_conditional_rules()
    section("Exact states (state.mbt)")
    prove_state_rules()
    section("Arrays (arrays.mbt)")
    prove_array_rules()
    section("Unsigned arithmetic and packed bytes (unsigned.mbt, bytes.mbt, slices.mbt)")
    prove_unsigned()
    prove_bytes()
    prove_slices()
    section("Symbolic execution (sym.mbt)")
    prove_sym_rules()
    section("Calls: call-free code and module triples (calls.mbt)")
    prove_calls()
    section("Adequacy: what a triple says about runs (adequacy.mbt)")
    prove_adequacy()
    section("Unordered byte regions and exact heap frames (regions.mbt)")
    prove_regions()
    section("Frames (frames.mbt)")
    prove_frame_steps()
    prove_return_stuck()
    prove_frame_safe()
    section("The call rule (call_rule.mbt)")
    prove_call_steps()
    prove_invoke_steps()
    prove_call_safe()
    prove_sl_call()
    section("Returns (returns.mbt)")
    define_safer()
    prove_safer_basics()
    prove_safer_seq()
    prove_ret_facts()
    prove_safer_label()
    prove_safer_frame()
    section("Function specs, returns and recursion (specs.mbt)")
    define_specs()
    prove_specs_basics()
    define_in_mod()
    prove_specs_rules()
    prove_disjunctive_triple()
    prove_call_g()
    prove_sym_g()
    section("Loops with parameters (loop_params.mbt)")
    prove_loop_params()
    section("Indirect calls (indirect.mbt)")
    prove_call_indirect_steps()
    prove_call_indirect_g()
    section("Examples (examples.mbt)")
    prove_examples()
    section("Loads preserving arbitrary heap assertions (readonly.mbt)")
    prove_readonly_load()
    prove_readonly_load(byte=true)
    section("Composing verified instruction fragments (chunks.mbt)")
    prove_chunk_example()
    prove_chunk_control_example()
    prove_false_labels()
    section("Specified aborts (abort.mbt)")
    define_abort()
    prove_abort_basics()
    prove_abort_sequencing()
    prove_abort_labels()
    prove_abort_traps()
    prove_abort_composition()
    define_abort_triple()
    prove_abort_triples()
    prove_abort_controls()
    prove_abort_control_triples()
    prove_abort_frames()
    prove_abort_unit_call()
    prove_abort_call_triple()
    prove_abort_adequacy()
    prove_abort_typed_controls()
    prove_abort_value_call()
    prove_abort_typed_control_triples()
    prove_abort_value_call_triple()
    prove_abort_structural()
    prove_abort_symbolic_examples()
    prove_g_chunk_example()
    prove_disjunctive_example()
    section("Bounded reduction and total correctness (termination.mbt)")
    prove_termination()
    prove_term_adequacy()
    prove_term_whole()
    prove_bound_contexts()
    prove_bound_labels()
    prove_step_bounds()
    prove_term_composition()
    prove_call_term()
    prove_ranked_loop()
    prove_sl_loop_term()
    prove_term_arms()
    section("Bulk memory, framed slices and linear reduction bounds")
    prove_bulk_steps()
    prove_bulk_byte()
    prove_bulk_induction()
    prove_bulk_regions()
    prove_bulk_slices()
    prove_bulk_termination()
    section("Integer SIMD lanes and framed 16-byte accesses")
    prove_simd_slices()
    prove_simd_lanes()
  }
  logic_store.mark_proof_end()
  if @theory.fast_load.val && @theory.has_interface("WasmLogic") {
    interface_matches.val = Some(
      logic_store.export_interface() == theory_interface,
    )
  }
}

///|
/// Prove this package and check its interface and metadata in a fresh process.
pub fn check_interface() -> Unit raise {
  let name = logic_store.theory()
  if @kernel.trusted_theories().any(t => t == name) {
    raise Failure(name + ": checking an interface requires a fresh process")
  }
  @theory.force_prove(name)
  load()
  let matches = match interface_matches.val {
    Some(result) => result
    None =>
      @theory.has_interface(name) &&
      logic_store.export_interface() == theory_interface
  }
  if !matches || export_meta() != interface_meta {
    raise Failure(
      name + " interface is out of date. Run python3 tools/gen_interface.py logic",
    )
  }
}

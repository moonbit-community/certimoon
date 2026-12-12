// Load Cminor before the C front-end declarations.

///|
let loaded : Ref[Bool] = Ref::{ val: false }

///|
pub fn build() -> Unit raise {
  if loaded.val {
    return
  }
  loaded.val = true
  @cminor.build()
  port.load(interface_aliases, prove_package)
}

///|
fn prove_package() -> Unit raise {
  define_ctypes_syntax()
  define_ctypes_composite()
  define_ctypes_type_operations()
  prove_ctypes_type_operations()
  define_ctypes_layout()
  prove_ctypes_layout()
  define_ctypes_fields()
  define_ctypes_access()
  define_ctypes_ranks_and_signatures()
  define_ctypes_composite_env()
  define_ctypes_program()
  define_ctypes_linkorder()
  prove_ctypes_linkorder()
  prove_ctypes_stability()
  prove_ctypes_complete_stability()
  prove_ctypes_field_stability()
  prove_ctypes_composite_members_complete()
  prove_ctypes_blockcopy()
  define_cop_syntax()
  define_cop_casts()
  define_cop_unary()
  define_cop_binarith()
  define_cop_add_sub()
  define_cop_numeric()
  define_cop_shifts()
  define_cop_comparisons()
  define_cop_fun_and_switch()
  define_cop_operations()
  define_cop_bitfields()
  define_cop_val_casted()
  prove_cop_casted()
  prove_cop_cast_val_is_casted()
  define_ctyping()
  prove_ctyping()
  define_csyntax()
  define_csem_environments()
  define_csem_locations()
  define_csem_variables()
  define_csem_switch()
  define_csem_cast_arguments()
  define_csem_lred()
  define_csem_rred()
  define_csem_callred()
  define_csem_contexts()
  define_csem_safety()
  prove_csem_selection_contexts()
  define_csem_states()
  define_csem_labels()
  define_csem_estep()
  define_csem_sstep()
  define_csem_semantics()
  prove_csem_single_events()
  define_clight()
  define_clight_environments()
  define_clight_locations()
  define_clight_variables()
  define_clight_switch()
  define_clight_eval()
  define_clight_states()
  define_clight_labels()
  define_clight_step()
  define_clight_semantics()
  prove_clight_receptive()
  cstrategy_define_simple()
  cstrategy_define_simple_eval()
  cstrategy_define_leftcontexts()
  cstrategy_prove_contexts()
  cstrategy_define_estep()
  cstrategy_define_safe()
  cstrategy_prove_safe()
  cstrategy_define_expr_kind()
  cstrategy_prove_kinds()
  cstrategy_define_inversion()
  cstrategy_prove_red_inversion()
  cstrategy_prove_context_inversion()
  cstrategy_prove_safe_inversion()
  cstrategy_define_semantics()
}

///|
pub fn load() -> Unit {
  build() catch { e => abort(e.to_string()) }
}

///|
pub fn verify() -> Int raise {
  let dependencies = @cminor.verify()
  build()
  for entry in port.store.iter() {
    let (name, th) = entry
    if !@kernel.hyp(th).is_empty() {
      raise Failure("compcert/cfrontend: verification left hypotheses: " + name)
    }
  }
  @holi.require_no_trusted("compcert/cfrontend")
  @testkit.check_axioms()
  dependencies + port.store.len()
}

///|
/// Prove this package and check its interface and aliases in a fresh process.
pub fn check_interface() -> Unit raise {
  port.check(interface_aliases, load)
}

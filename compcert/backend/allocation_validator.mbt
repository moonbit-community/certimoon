// CompCert v3.18, backend/Allocation.v, validation and translation.
// See allocation.mbt for the license. The external regalloc parameter
// is a function argument. Neither its success nor any property of its
// output is assumed. The error monad sequences inference, allocation
// and validation in the order used by CompCert.

///|
let allocation_regalloc_ty : String = "(Rtl_function) -> Res[Ltl_function]"

///|
let allocation_map_ty : String = "(Res[Allocation_eqs], Ptree_tree[Res[Allocation_eqs]])"

///|
fn define_allocation_validator() -> Unit raise {
  let fns = "∀ f : Rtl_function, ∀ tf : Ltl_function, "
  let env = "∀ env : \{cmty_te}, "
  let entry = "rtl_fn_entrypoint(f)"
  let at_entry = "pmap_get(\{entry}, an)"
  let analysis = "∀ an : \{allocation_map_ty}, "
  let failed = @lib.coq_string("invalid register allocation at entry point")
  let diverges = @lib.coq_string("allocation analysis diverges")
  def("allocation_check_entrypoints_aux", fns + env + (
    #|∀ e1 : Allocation_eqs, allocation_check_entrypoints_aux(f, tf, env, e1) ==
    #|  (match allocation_pair_entrypoints(f, tf) {
    #|    NONE => NONE;
    #|    SOME(mv) =>
    #|      match allocation_track_moves(env, mv, e1) {
    #|        NONE => NONE;
    #|        SOME(e2) =>
    #|          if allocation_compat_entry(rtl_fn_params(f), loc_parameters(rtl_fn_sig(f)), e2) &&
    #|             allocation_can_undef(destroyed_at_function_entry, e2) &&
    #|             rtl_fn_stacksize(f) == ltl_fn_stacksize(tf) && rtl_fn_sig(f) == ltl_fn_sig(tf) {
    #|            SOME(one)
    #|          } else { NONE }
    #|      }
    #|  })
  ))
  def("allocation_check_entrypoints", fns + env + "∀ shapes : Ptree_tree[Allocation_block_shape], " + analysis + (
    #|allocation_check_entrypoints(f, tf, env, shapes, an) ==
    $|  bind(allocation_transfer(f, env, shapes, \{entry}, \{at_entry}), (e1 : Allocation_eqs) =>
    #|    match allocation_check_entrypoints_aux(f, tf, env, e1) {
    $|      NONE => Error(msg(\{failed}));
    #|      SOME(u) => OK(one)
    #|    })
  ))
  let pairs = "allocation_pair_codes(f, tf)"
  def("allocation_check_function", fns + env + (
    #|allocation_check_function(f, tf, env) ==
    $|  (match allocation_analyze(f, env, \{pairs}) {
    $|    NONE => Error(msg(\{diverges}));
    $|    SOME(an) => allocation_check_entrypoints(f, tf, env, \{pairs}, an)
    #|  })
  ))
  let ra = "∀ regalloc : \{allocation_regalloc_ty}, "
  def("allocation_transf_function", ra + (
    #|∀ f : Rtl_function, allocation_transf_function(regalloc, f) ==
    $|  bind(rtltyping_type_function(f), (env : \{cmty_te}) =>
    #|    bind(regalloc(f), (tf : Ltl_function) =>
    #|      bind(allocation_check_function(f, tf, env), (u : Unit) => OK(tf))))
  ))
  def("allocation_transf_fundef", ra + (
    #|∀ fd : Fundef[Rtl_function], allocation_transf_fundef(regalloc, fd) ==
    #|  transf_partial_fundef(allocation_transf_function(regalloc), fd)
  ))
  def("allocation_transf_program", ra + (
    #|∀ p : Program[Fundef[Rtl_function], Unit], allocation_transf_program(regalloc, p) ==
    #|  transform_partial_program(allocation_transf_fundef(regalloc), p)
  ))
}

// CompCert's cfrontend/Csem.v (v3.18), semantics_single_events.
// See csem.mbt for the license and porting notes.

///|
fn prove_csem_single_events() -> Unit raise {
  let substitute = @tactics.repeat_tac(@tactics.first_x_assum(eq => {
    let (left, right) = @kernel.dest_eq(@kernel.concl(eq))
    if @kernel.is_var(left) { @tactics.subst_all_tac(eq) }
    else if @kernel.is_var(right) { @tactics.subst_all_tac(@equal.sym(eq)) }
    else { @tactics.no_tac }
  }))
  let bounded = seq([
    strip(),
    substitute,
    rw([thm("e0"), @lists.thm("LENGTH")]),
    @tactics.try_tac(@tactics.conv_tac(@calc_num.num_reduce_conv)),
    rw([]),
  ])
  let trace_bound = (eliminators : Array[String], bounds : Array[String]) => seq([
    rw(eliminators.map(thm)),
    bounded,
    @tactics.first(@list.List(bounds.map(name =>
      @tactics.first_assum(h => @tactics.accept_tac(@drule.match_mp(thm(name))(h)))
    ))),
  ])
  let loc = "∀ ge : Csem_genv, ∀ ty : Ctypes_type, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Word[64], ∀ bf : Ctypes_bitfield"
  lemma(
    "csem_deref_loc_trace_length",
    "\{loc}, ∀ t : List[Event], ∀ v : Val, csem_deref_loc(ge, ty, m, b, ofs, bf, t, v) → LENGTH(t) <= 1",
    seq([rw([thm("csem_deref_loc_cases"), thm("volatile_load_cases")]), bounded]),
  )
  lemma(
    "csem_assign_loc_trace_length",
    "\{loc}, ∀ v : Val, ∀ t : List[Event], ∀ m' : Mem, ∀ v' : Val, csem_assign_loc(ge, ty, m, b, ofs, bf, v, t, m', v') → LENGTH(t) <= 1",
    seq([rw([thm("csem_assign_loc_cases"), thm("volatile_store_cases")]), bounded]),
  )
  lemma(
    "csem_rred_trace_length",
    "∀ ge : Csem_genv, ∀ a : Csyntax_expr, ∀ m : Mem, ∀ t : List[Event], ∀ a' : Csyntax_expr, ∀ m' : Mem, csem_rred(ge, a, m, t, a', m') → LENGTH(t) <= 1",
    trace_bound(
      ["csem_rred_cases"],
      ["csem_deref_loc_trace_length", "csem_assign_loc_trace_length", "external_call_trace_length"],
    ),
  )
  lemma(
    "csem_semantics_single_events",
    "∀ p : Csyntax_program, smallstep_single_events(csem_semantics(p))",
    trace_bound(
      ["smallstep_single_events", "csem_semantics", "smallstep_semantics_gen", "smallstep_run",
        "smallstep_step", "smallstep_globalenv", "csem_step", "csem_estep_cases", "csem_sstep_cases"],
      ["csem_rred_trace_length", "external_call_trace_length"],
    ),
  )
}

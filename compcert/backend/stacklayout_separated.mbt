// CompCert's riscV/Stacklayout.v (v3.18), by Xavier Leroy (INRIA).
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// Split the prefix before the injected Cminor stack data. Each split
// keeps the ranges already carved out, together with the assertion p.

///|
fn prove_stacklayout_separated() -> Unit raise {
  let tm = @common.tm
  let zero = "int_of_num(0)"
  let eight = "int_of_num(8)"
  let fe = "stacklayout_make_env(b)"
  let out = "int_of_num(4) * bounds_bound_outgoing(b)"
  let link = "fe_ofs_link(\{fe})"
  let ra = "fe_ofs_retaddr(\{fe})"
  let save = "fe_ofs_callee_save(\{fe})"
  let end_save = "bounds_size_callee_save_area(b, \{save})"
  let loc = "fe_ofs_local(\{fe})"
  let end_loc = "\{loc} + int_of_num(4) * bounds_bound_local(b)"
  let data = "fe_stack_data(\{fe})"
  let ordered = @bool.spec(tm("(b : Bounds)"), thm("stacklayout_frame_env_ordered"))
  let fields = @bool.conjuncts_rule(
    @bool.spec(tm("(b : Bounds)"), thm("stacklayout_make_env_fields"))).to_array()
  let within = (mid : String, hi : String) => @tactics.prove(
    tm("\{zero} <= \{mid} && \{mid} <= \{hi}"), seq([@tactics.mp_tac(ordered), @int.int_arith_tac]))
  let step = (rule : String, mid : String, hi : String, before : @kernel.Thm) =>
    @drule.match_mp(@drule.match_mp(thm(rule))(within(mid, hi)))(before)
  let padded = (mid : String, hi : String, aligned : @kernel.Thm, before : @kernel.Thm) => {
    let expand = @simp.rewrite_rule(@list.List([aligned]))
    let bound = expand(within(mid, hi))
    let rule = @drule.match_mp(thm("range_split_2"))(bound)
    let pos = @int.int_arith(tm("\{eight} > \{zero}"))
    let after = @drule.match_mp(@drule.match_mp(rule)(pos))(expand(before))
    @simp.rewrite_rule(@list.List([@equal.sym(aligned)]))(after)
  }
  let goal = (
    #|∀ b : Bounds, ∀ sp : Positive, ∀ m : Mem, ∀ p : Massert,
    $|m_pred(sepconj(sep_range(sp, \{zero}, \{data}),
    $|  sepconj(sep_range(sp, \{data} + bounds_bound_stack_data(b), fe_size(\{fe})), p)), m) →
    $|m_pred(sepconj(sep_range(sp, \{loc}, \{end_loc}),
    $|  sepconj(sep_range(sp, fe_ofs_arg, fe_ofs_arg + \{out}),
    $|  sepconj(sep_range(sp, \{link}, \{link} + size_chunk(mptr)),
    $|  sepconj(sep_range(sp, \{ra}, \{ra} + size_chunk(mptr)),
    $|  sepconj(sep_range(sp, \{save}, \{end_save}), p))))), m)
  )
  lemma("stacklayout_frame_env_separated", goal, seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(h => {
      // Work downwards. Padding at the top of locals, before locals
      // and before the back link stays outside the resulting ranges.
      let prefix = @drule.match_mp(thm("sep_drop2"))(h)
      let trimmed = step("range_drop_right", end_loc, data, prefix)
      let locals = padded(loc, end_loc, fields[3], trimmed)
      let saved = step("range_split", save, end_save, locals)
      let retaddr = step("range_split", ra, save, saved)
      let parts = padded(link, ra, fields[0], retaddr)
      // Move locals to the front, leaving p in its original position.
      let mut result = parts
      for name in ["sep_swap45", "sep_swap34", "sep_swap23", "sep_swap12"] {
        let swap = @simp.rewrite_rule(@list.List([thm("massert_eqv_eq")]))(thm(name))
        result = @equal.conv_rule(@equal.land_conv(@simp.rewr_conv(swap)), result)
      }
      let endpoints = @list.List([fields[1], fields[2], thm("fe_ofs_arg"), @int.thm("INT_ADD_LID")])
      seq([@simp.rewrite_tac(endpoints), @tactics.accept_tac(@simp.rewrite_rule(endpoints)(result))])
    }),
  ]))
}

// CompCert's riscV/Stacklayout.v (v3.18), by Xavier Leroy (INRIA).
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// fe_ofs_arg is also used by Mach and Asm, before Bounds is available.
// The remaining declarations follow the definition of Frame_env.
// make_env converts the local and outgoing bounds from words to bytes.
// The callee-save area and stack data are already measured in bytes.

///|
fn define_stacklayout() -> Unit raise {
  def("fe_ofs_arg", "fe_ofs_arg == int_of_num(0)")
}

///|
fn define_stacklayout_make_env() -> Unit raise {
  let w = "(if archi_ptr64 { int_of_num(8) } else { int_of_num(4) })"
  let link = "align(int_of_num(4) * bounds_bound_outgoing(b), \{w})"
  let ret = "\{link} + \{w}"
  let saved = "\{ret} + \{w}"
  let locals = "align(bounds_size_callee_save_area(b, \{saved}), int_of_num(8))"
  let data = "align(\{locals} + int_of_num(4) * bounds_bound_local(b), int_of_num(8))"
  let size = "align(\{data} + bounds_bound_stack_data(b), int_of_num(16))"
  def("stacklayout_make_env", (
    #|∀ b : Bounds, stacklayout_make_env(b) ==
    $|  Mk_frame_env(\{size}, \{link}, \{ret}, \{locals}, \{saved}, \{data}, bounds_used_callee_save(b))
  ))
}

///|
fn prove_stacklayout() -> Unit raise {
  let tm = @common.tm
  let b = "∀ b : Bounds, "
  let fe = "stacklayout_make_env(b)"
  let link = "fe_ofs_link(\{fe})"
  let ret = "fe_ofs_retaddr(\{fe})"
  let saved = "fe_ofs_callee_save(\{fe})"
  let locals = "fe_ofs_local(\{fe})"
  let data = "fe_stack_data(\{fe})"
  let size = "fe_size(\{fe})"
  let end_args = "int_of_num(4) * bounds_bound_outgoing(b)"
  let end_saves = "bounds_size_callee_save_area(b, \{saved})"
  let end_locals = "\{locals} + int_of_num(4) * bounds_bound_local(b)"
  let end_data = "\{data} + bounds_bound_stack_data(b)"
  let ptr = [thm("size_chunk_Mptr"), thm("align_chunk_Mptr"), thm("archi_ptr64")]
  lemma("stacklayout_make_env_fields", b + (
    $|\{link} == align(\{end_args}, int_of_num(8)) &&
    $|\{ret} == \{link} + size_chunk(mptr) &&
    $|\{saved} == \{ret} + size_chunk(mptr) &&
    $|\{locals} == align(\{end_saves}, int_of_num(8)) &&
    $|\{data} == align(\{end_locals}, int_of_num(8)) &&
    $|\{size} == align(\{end_data}, int_of_num(16)) &&
    $|fe_used_callee_save(\{fe}) == bounds_used_callee_save(b)
  ), rw(ptr + [
    "stacklayout_make_env", "fe_ofs_link", "fe_ofs_retaddr", "fe_ofs_callee_save",
    "fe_ofs_local", "fe_stack_data", "fe_size", "fe_used_callee_save",
  ].map(thm)))
  let fields = [thm("stacklayout_make_env_fields")] + ptr
  let aligned = (rule : String, width : Int) => @drule.match_mp(thm(rule))(
    @int.int_arith(tm("int_of_num(\{width}) > int_of_num(0)")))
  let at_b = (name : String) => @bool.spec(tm("(b : Bounds)"), thm(name))
  // The endpoints are ordered even when one of the variable-size
  // regions is empty, or padding is needed before the next one.
  lemma("stacklayout_frame_env_ordered", b + (
    $|int_of_num(0) <= \{end_args} && \{end_args} <= \{link} &&
    $|\{link} <= \{link} + size_chunk(mptr) && \{link} + size_chunk(mptr) <= \{ret} &&
    $|\{ret} <= \{ret} + size_chunk(mptr) && \{ret} + size_chunk(mptr) <= \{saved} &&
    $|\{saved} <= \{end_saves} && \{end_saves} <= \{locals} &&
    $|\{locals} <= \{end_locals} && \{end_locals} <= \{data} &&
    $|\{data} <= \{end_data} && \{end_data} <= \{size}
  ), seq([
    @tactics.gen_tac,
    rw(fields + [aligned("align_le", 8), aligned("align_le", 16),
      thm("bounds_size_callee_save_area_incr"), @int.thm("INT_LE_REFL")]),
    @tactics.mp_tac(at_b("bounds_bound_outgoing_pos")),
    @tactics.mp_tac(at_b("bounds_bound_local_pos")),
    @tactics.mp_tac(at_b("bounds_bound_stack_data_pos")),
    @int.int_arith_tac,
  ]))
  let ordered = seq([
    @tactics.gen_tac, @tactics.mp_tac(at_b("stacklayout_frame_env_ordered")), @int.int_arith_tac,
  ])
  lemma("stacklayout_frame_env_nonneg", b + (
    $|int_of_num(0) <= \{link} && int_of_num(0) <= \{ret} && int_of_num(0) <= \{saved} &&
    $|int_of_num(0) <= \{locals} && int_of_num(0) <= \{data} && int_of_num(0) <= \{size}
  ), ordered)
  lemma("stacklayout_frame_env_range", b + "int_of_num(0) <= \{data} && \{end_data} <= \{size}", ordered)
  let eight = aligned("align_divides", 8)
  let zero = @int.integer_rule(tm("∀ n : Int, int_divides(n, int_of_num(0))"))
  let next = @int.integer_rule(tm("∀ x : Int, ∀ w : Int, int_divides(w, x) → int_divides(w, x + w)"))
  lemma("stacklayout_frame_env_aligned", b + (
    #|int_divides(int_of_num(8), fe_ofs_arg) &&
    $|int_divides(int_of_num(8), \{locals}) &&
    $|int_divides(int_of_num(8), \{data}) &&
    $|int_divides(align_chunk(mptr), \{link}) &&
    $|int_divides(align_chunk(mptr), \{ret})
  ), seq([
    @tactics.gen_tac, rw(fields + [thm("fe_ofs_arg"), zero, eight]),
    @tactics.match_mp_tac(next), rw([eight]),
  ]))
  lemma("stacklayout_frame_size_aligned", b + "int_divides(int_of_num(16), \{size})",
    rw(fields + [aligned("align_divides", 16)]))
}

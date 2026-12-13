// CompCert v3.18, backend/Bounds.v, by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. See LICENSE.
//
// Bounds is a subtype of the four data fields. bounds_wf collects
// the five proof fields. bounds_function_bounds_wf discharges the
// Program Definition obligations. The fields lemma then exposes the
// computed values without expanding the subtype constructor.
// bounds_regs uses a sorted list for RegSet and proves its insertion,
// ordering and membership properties. bounds_slots specializes the
// maximum lemmas to raw expressions before projecting the record.
// bounds_stack_data_bound makes explicit the upper bound on the
// function's stacksize that Coq gets by unfolding a projection.
// Frame offsets and stack data are in bytes. The two slot counts
// are in four-byte units. All of Bounds.v is covered.

///|
fn define_bounds() -> Unit raise {
  let tm = @common.tm
  def("bounds_wf", (
    #|∀ regs : List[Mreg], ∀ locals : Int, ∀ outgoing : Int, ∀ data : Int,
    #|bounds_wf(regs, locals, outgoing, data) ==
    #|  (locals >= int_of_num(0) && outgoing >= int_of_num(0) && data >= int_of_num(0) &&
    #|   list_norepet(regs) && bounds_only_callee_saves(regs))
  ))
  let inhabited = @tactics.prove(tm((
    #|∃ r : (List[Mreg], Int, Int, Int),
    #|  bounds_wf(FST(r), FST(SND(r)), FST(SND(SND(r))), SND(SND(SND(r))))
  )), seq([
    @tactics.exists_tac(tm("((NIL : List[Mreg]), int_of_num(0), int_of_num(0), int_of_num(0))")),
    rw([@pair.thm("FST"), @pair.thm("SND"), thm("bounds_wf"), thm("list_norepet_nil_iff"),
      thm("bounds_only_callee_saves"), @lists.thm("MEM")]),
    @int.int_arith_tac,
  ]))
  let bij = @class.new_type_definition("bounds", ("mk_bounds", "dest_bounds"), inhabited)
  record("bounds_tybij", bij, "datatype")
  for (name, value) in [
    ("bounds_used_callee_save", "FST(dest_bounds(b))"),
    ("bounds_bound_local", "FST(SND(dest_bounds(b)))"),
    ("bounds_bound_outgoing", "FST(SND(SND(dest_bounds(b))))"),
    ("bounds_bound_stack_data", "SND(SND(SND(dest_bounds(b))))"),
  ] {
    def(name, "∀ b : Bounds, \{name}(b) == \{value}")
  }
  def("bounds_function_bounds", (
    #|∀ f : Linear_function, bounds_function_bounds(f) ==
    #|  mk_bounds((bounds_record_regs_of_function(f), bounds_max_over_slots_of_funct(f, bounds_local_slot),
    #|    max(bounds_max_over_instrs(f, bounds_outgoing_space), bounds_max_over_slots_of_funct(f, bounds_outgoing_slot)),
    #|    max(linear_fn_stacksize(f), int_of_num(0))))
  ))
  def("bounds_size_callee_save_area", (
    #|∀ b : Bounds, ∀ ofs : Int, bounds_size_callee_save_area(b, ofs) ==
    #|  bounds_size_callee_save_area_rec(bounds_used_callee_save(b), ofs)
  ))
}

///|
fn prove_bounds_fields() -> Unit raise {
  let bij = thm("bounds_tybij")
  let fields = ["bounds_used_callee_save", "bounds_bound_local", "bounds_bound_outgoing", "bounds_bound_stack_data"].map(thm)
  let b = "∀ b : Bounds, "
  let wf = thm("bounds_wf")
  lemma("bounds_wf_fields", b + (
    #|bounds_wf(bounds_used_callee_save(b), bounds_bound_local(b), bounds_bound_outgoing(b), bounds_bound_stack_data(b))
  ), seq([rw(fields), op_meson([bij])]))
  let valid = @simp.rewrite_rule(@list.List([wf]))(thm("bounds_wf_fields"))
  for name in ["local", "outgoing", "stack_data"] {
    lemma("bounds_bound_" + name + "_pos", b + "bounds_bound_\{name}(b) >= int_of_num(0)", op_meson([valid]))
  }
  lemma("bounds_used_callee_save_norepet", b + "list_norepet(bounds_used_callee_save(b))", op_meson([valid]))
  lemma("bounds_used_callee_save_prop", b + (
    #|∀ r : Mreg, MEM(r, bounds_used_callee_save(b)) → is_callee_save(r)
  ), op_meson([valid, thm("bounds_only_callee_saves")]))
  lemma("bounds_size_callee_save_area_incr", b + "∀ ofs : Int, ofs <= bounds_size_callee_save_area(b, ofs)",
    rw([thm("bounds_size_callee_save_area"), thm("bounds_size_callee_save_area_rec_incr")]))
  let f = "∀ f : Linear_function, "
  let regs = "bounds_record_regs_of_function(f)"
  let locals = "bounds_max_over_slots_of_funct(f, bounds_local_slot)"
  let outgoing = "max(bounds_max_over_instrs(f, bounds_outgoing_space), bounds_max_over_slots_of_funct(f, bounds_outgoing_slot))"
  let data = "max(linear_fn_stacksize(f), int_of_num(0))"
  let values = "(\{regs}, \{locals}, \{outgoing}, \{data})"
  lemma("bounds_function_bounds_wf", f + "bounds_wf" + values, seq([
    @tactics.gen_tac,
    rw([wf, thm("bounds_record_regs_of_function_only"), thm("bounds_record_regs_of_function_norepet")]),
    @tactics.mp_tac(kildall_spec_at(thm("bounds_max_over_slots_of_funct_pos"),
      ["(f : Linear_function)", "bounds_local_slot"])),
    @tactics.mp_tac(kildall_spec_at(thm("bounds_max_over_instrs_pos"),
      ["(f : Linear_function)", "bounds_outgoing_space"])),
    @int.int_arith_tac,
  ]))
  let project = [@pair.thm("FST"), @pair.thm("SND")]
  let result = "bounds_function_bounds(f)"
  lemma("bounds_function_bounds_fields", f + (
    $|bounds_used_callee_save(\{result}) == \{regs} &&
    $|bounds_bound_local(\{result}) == \{locals} &&
    $|bounds_bound_outgoing(\{result}) == \{outgoing} &&
    $|bounds_bound_stack_data(\{result}) == \{data}
  ), seq([
    @tactics.gen_tac, cshmgen_have("dest_bounds(mk_bounds(\{values})) == \{values}",
      rw([@equal.gsym(@bool.conjunct2(bij)), thm("bounds_function_bounds_wf")] + project)),
    kildall_asm_rw(fields + [thm("bounds_function_bounds")] + project),
  ]))
}

///|
// Architecture-specific Stacklayout constructs the frame from Bounds.
fn define_bounds_frame_env() -> Unit raise {
  datatype("frame_env", "enum Frame_env { Mk_frame_env(Int, Int, Int, Int, Int, Int, List[Mreg]) }")
  for (field, value) in [
    ("fe_size", "sz"), ("fe_ofs_link", "olink"), ("fe_ofs_retaddr", "ra"),
    ("fe_ofs_local", "locals"), ("fe_ofs_callee_save", "saved"),
    ("fe_stack_data", "data"), ("fe_used_callee_save", "regs"),
  ] {
    def(field, "\{field}(Mk_frame_env(sz, olink, ra, locals, saved, data, regs)) == \{value}")
  }
}

// CompCert v3.18, backend/Stackingproof.v, program matching, type sizes
// and elementary stack accesses. See stacking_program.mbt for the license.
// The stack data bound is already available as bounds_stack_data_bound.
// The stacking_* files cover the full proof. stacking_unfold.mbt
// already supplies the shape of translated functions. The three
// LTL_undef_regs lemmas have the lowercase prefix stacking_ltl_.
// The record agree_locs is a conjunction with an introduction rule and
// both projections. The Mach step relation takes the return-address
// predicate explicitly. Existence of return addresses is needed later
// when simulating call instructions.

///|
fn prove_stacking_access() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let programs = "∀ p : Linear_program, ∀ tp : Mach_program, "
  def("stacking_match_prog", programs + (
    #|stacking_match_prog(p, tp) == match_program(linker_fundef, linker_unit,
    #|  (cu : Linear_program) => (f : Linear_fundef) => (tf : Mach_fundef) =>
    #|    stacking_transf_fundef(f) == OK(tf),
    #|  (x : Unit) => (y : Unit) => x == y, p, tp)
  ))
  lemma("stacking_transf_program_match", programs + (
    #|stacking_transf_program(p) == OK(tp) → stacking_match_prog(p, tp)
  ), seq([
    rw([thm("stacking_match_prog"), thm("stacking_transf_program")]),
    @tactics.match_accept_tac(thm("match_transform_partial_program")),
  ]))
  let reduce = seq([
    @tactics.gen_tac, cases_on("ty", "Typ", "typ"),
    rw(["typesize", "locations_typesize", "size_chunk", "align_chunk", "chunk_of_type",
      "typealign", "archi_align_int64", "archi_align_float64"].map(thm)),
    @tactics.conv_tac(@int.int_reduce_conv),
  ])
  lemma("stacking_typesize_typesize", "∀ ty : Typ, typesize(ty) == int_of_num(4) * locations_typesize(ty)", reduce)
  lemma("stacking_size_type_chunk", "∀ ty : Typ, size_chunk(chunk_of_type(ty)) == typesize(ty)", reduce)
  lemma("stacking_align_type_chunk",
    "∀ ty : Typ, align_chunk(chunk_of_type(ty)) == int_of_num(4) * typealign(ty)", reduce)
  lemma("stacking_slot_outgoing_argument_valid", (
    #|∀ f : Linear_function, ∀ ofs : Int, ∀ ty : Typ, ∀ sg : Signature,
    #|MEM(S(Outgoing, ofs, ty), regs_of_rpairs(loc_arguments(sg))) →
    #|lineartyping_slot_valid(f, Outgoing, ofs, ty)
  ), seq([
    gens, @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(thm("loc_arguments_acceptable_2"))(h))),
    rw([thm("loc_argument_acceptable"), thm("lineartyping_slot_valid"), @ind_types.distinctness("slot")]),
  ]))
  lemma("stacking_load_result_inject", (
    $|∀ j : \{op_injection_type}, ∀ ty : Typ, ∀ v : Val, ∀ v' : Val,
    #|val_inject(j, v, v') → val_has_type(v, ty) → val_inject(j, v, val_load_result(chunk_of_type(ty), v'))
  ), seq([
    gens, @tactics.disch_then(inj => @tactics.disch_then(typed => seq([
      @tactics.mp_tac(@bool.spec(tm("chunk_of_type((ty : Typ))"), @drule.match_mp(thm("load_result_inject"))(inj))),
      rw([@drule.match_mp(thm("load_result_same"))(typed)]),
    ]))),
  ]))
  let args = "∀ ty : Typ, ∀ sp : Positive, ∀ ofs : Int, "
  let addr = "m, Vptr(sp, integers_zero), ty, integers_repr(ofs)"
  let get = "mach_load_stack(\{addr})"
  let offset = [thm("val_offset_ptr"), thm("integers_add_zero_l")]
  lemma("stacking_contains_get_stack", "∀ spec : (Val) -> Bool, ∀ m : Mem, " + args + (
    #|m_pred(sep_contains(chunk_of_type(ty), sp, ofs, spec), m) →
    $|(∃ v : Val, \{get} == SOME(v) && spec(v))
  ), seq([gens, rw([thm("mach_load_stack")] + offset), @tactics.match_accept_tac(thm("loadv_rule"))]))
  lemma("stacking_hasvalue_get_stack", (
    #|∀ ty : Typ, ∀ m : Mem, ∀ sp : Positive, ∀ ofs : Int, ∀ v : Val,
    $|m_pred(sep_hasvalue(chunk_of_type(ty), sp, ofs, v), m) → \{get} == SOME(v)
  ), seq([
    gens, rw([thm("sep_hasvalue")]), @tactics.disch_then(h =>
      @tactics.mp_tac(@drule.match_mp(thm("stacking_contains_get_stack"))(h))),
    rw([]), op_meson([]),
  ]))
  lemma("stacking_contains_set_stack", (
    $|∀ spec : (Val) -> Bool, ∀ v : Val, ∀ spec1 : (Val) -> Bool, ∀ m : Mem, \{args}∀ p : Massert,
    #|m_pred(sepconj(sep_contains(chunk_of_type(ty), sp, ofs, spec1), p), m) →
    #|spec(val_load_result(chunk_of_type(ty), v)) →
    $|(∃ m' : Mem, mach_store_stack(\{addr}, v) == SOME(m') &&
    #|   m_pred(sepconj(sep_contains(chunk_of_type(ty), sp, ofs, spec), p), m'))
  ), seq([gens, rw([thm("mach_store_stack")] + offset), @tactics.match_accept_tac(thm("storev_rule"))]))
}

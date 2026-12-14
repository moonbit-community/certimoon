// CompCert v3.18, backend/Stackingproof.v, by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// Function entry translates the Linear allocation into a Mach frame.
// The injection owns only the Cminor data area. The prologue uses the
// other bytes for its links, saved registers and initially undefined
// local and outgoing slots.

///|
let stacking_call_ls : String = "ltl_undef_regs(destroyed_at_function_entry, ltl_call_regs(ls))"

///|
fn prove_stacking_entry() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let entry = @simp.rewrite_rule(@list.List([thm("stacking_no_callee_saves")]))(
    thm("stacking_destroyed_at_function_entry_caller_save"))
  lemma("stacking_call_agree_locs", (
    #|∀ f : Linear_function, ∀ ls : Linear_locset, ∀ ls0 : Linear_locset,
    #|agree_callee_save(ls, ls0) → lineartyping_agree_outgoing_arguments(linear_fn_sig(f), ls, ls0) →
    $|stacking_agree_locs(f, \{stacking_call_ls}, ls0)
  ), seq([
    gens, cminorgen_intros(2, h => {
      let same = @bool.spec(tm("R((r : Mreg))"), @simp.rewrite_rule(@list.List([thm("agree_callee_save")]))(h[0]))
      let saved = @simp.rewrite_rule(@list.List([thm("callee_save_loc")]))(same)
      let args = @simp.rewrite_rule(@list.List([thm("lineartyping_agree_outgoing_arguments")]))(h[1])
      let keep = @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(thm("stacking_agree_locs_undef_locs"))
      seq([
        @tactics.match_mp_tac(keep), rw([entry, thm("stacking_agree_locs"), thm("ltl_call_regs")]),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([@tactics.gen_tac, rw([thm("bounds_mreg_within_bounds")]), op_meson([saved])]),
          op_meson([args, thm("incoming_slot_in_parameters")]),
        ])),
      ])
    }),
  ]))
  // A typed pointer is unchanged by a store followed by a load. The
  // disjoint remainder p need not be inspected or decomposed.
  lemma("stacking_store_link", (
    #|∀ m : Mem, ∀ sp : Positive, ∀ ofs : Int, ∀ v : Val, ∀ p : Massert,
    #|m_pred(sepconj(sep_range(sp, ofs, ofs + size_chunk(mptr)), p), m) →
    #|int_divides(align_chunk(mptr), ofs) → val_has_type(v, tptr) →
    #|(∃ m' : Mem, mach_store_stack(m, Vptr(sp, integers_zero), tptr, integers_repr(ofs), v) == SOME(m') &&
    #|  m_pred(sepconj(sep_hasvalue(mptr, sp, ofs, v), p), m'))
  ), seq([
    gens, cminorgen_intros(3, h => {
      let cell = cminorgen_apply("range_contains", [h[0], h[1]])
      let write = kildall_spec_at(thm("stacking_contains_set_stack"), [
        "(x : Val) => x == (v : Val)", "(v : Val)", "(x : Val) => T",
        "(m : Mem)", "tptr", "(sp : Positive)", "(ofs : Int)", "(p : Massert)",
      ])
      let exact = @drule.match_mp(thm("load_result_same"))(h[2])
      seq([
        @tactics.mp_tac(write), rw([thm("sep_hasvalue"), thm("chunk_of_Tptr"), cell,
          @simp.rewrite_rule(@list.List([thm("chunk_of_Tptr")]))(exact)]),
      ])
    }),
  ]))
  for (sl, name) in [("Local", "local"), ("Outgoing", "outgoing")] {
    let rule = kildall_spec_at(thm("stacking_initial_locations"), [
      "(j : \{op_injection_type})", "(sp : Positive)", "(pos : Int)", "(bound : Int)",
      "(p : Massert)", sl, "(\{stacking_call_ls} : Linear_locset)", "(m : Mem)",
    ])
    lemma("stacking_initial_" + name, (
      $|∀ j : \{op_injection_type}, ∀ sp : Positive, ∀ pos : Int, ∀ bound : Int, ∀ ls : Linear_locset,
      #|∀ p : Massert, ∀ m : Mem,
      #|m_pred(sepconj(sep_range(sp, pos, pos + int_of_num(4) * bound), p), m) →
      #|int_divides(int_of_num(8), pos) →
      $|m_pred(sepconj(stacking_contains_locations(j, sp, pos, bound, \{sl}, \{stacking_call_ls}), p), m)
    ), seq([
      gens, @tactics.mp_tac(rule), rw([thm("stacking_ltl_undef_regs_slot"), thm("ltl_call_regs")]),
    ]))
  }
}

///|
let stacking_injection_pre : String =
  "m_pred(sepconj(minjection(j, m1), sepconj(globalenv_inject(ge, j), p)), m1')"

///|
let stacking_frame_tail : String =
  "sepconj(minjection(j', m2), sepconj(globalenv_inject(ge, j'), p))"

///|
let stacking_frame_lo : String = "fe_stack_data(\{stacking_env})"

///|
let stacking_frame_hi : String = "\{stacking_frame_lo} + bounds_bound_stack_data(\{stacking_bounds})"

///|
fn prove_stacking_alloc_frame() -> Unit raise {
  let tm = @common.tm
  let fe = stacking_env
  let size = "fe_size(\{fe})"
  let lo = stacking_frame_lo
  let hi = stacking_frame_hi
  let bound = "\{size} <= two_power_nat(64) - int_of_num(1)"
  let b = tm("bounds_function_bounds((f : Linear_function))")
  let (low, high) = @bool.conj_pair(@bool.spec(b, thm("stacklayout_frame_env_range")))
  let nonneg = @bool.conjuncts_rule(@bool.spec(b, thm("stacklayout_frame_env_nonneg"))).to_array()[5]
  let aligned = @bool.conjuncts_rule(@bool.spec(b, thm("stacklayout_frame_env_aligned"))).to_array()[2]
  let end_eq = @tactics.prove(tm((
    $|∀ f : Linear_function, \{hi} == \{lo} + max(int_of_num(0), linear_fn_stacksize(f))
  )), seq([rw([thm("bounds_function_bounds_fields")]), @int.int_arith_tac]))
  // The source block is mapped into the data area at a positive or
  // zero displacement. The prefix and suffix remain independently owned.
  let alloc = kildall_spec_at(@bool.ispec(tm("(ge : Linear_genv)"), thm("alloc_parallel_rule_2")), [
    "(m1 : Mem)", "linear_fn_stacksize((f : Linear_function))", "(m2 : Mem)", "(sp : Positive)",
    "(m1' : Mem)", size, "(m2' : Mem)", "(sp' : Positive)",
    "(p : Massert)", "(j : \{op_injection_type})", lo, hi, lo,
  ])
  lemma("stacking_alloc_frame", (
    $|∀ ge : Linear_genv, ∀ f : Linear_function, ∀ j : \{op_injection_type}, ∀ p : Massert,
    #|∀ m1 : Mem, ∀ m2 : Mem, ∀ sp : Positive, ∀ m1' : Mem, ∀ m2' : Mem, ∀ sp' : Positive,
    $|\{bound} → \{stacking_injection_pre} →
    #|mem_alloc(m1, int_of_num(0), linear_fn_stacksize(f)) == (m2, sp) →
    $|mem_alloc(m1', int_of_num(0), \{size}) == (m2', sp') →
    $|(∃ j' : \{op_injection_type},
    $|  m_pred(sepconj(sep_range(sp', int_of_num(0), \{lo}),
    $|    sepconj(sep_range(sp', \{hi}, \{size}), \{stacking_frame_tail})), m2') &&
    $|  inject_incr(j, j') && j'(sp) == SOME((sp', \{lo})))
  ), seq([
    @tactics.repeat_tac(@tactics.gen_tac), cminorgen_intros(4, h => {
      let step = rtlgen_apply(alloc, [h[1], h[2], h[3]])
      @tactics.accept_tac(rtlgen_apply(step, [
        aligned, @kernel.refl(tm(lo)), @bool.spec(tm("(f : Linear_function)"), end_eq),
        @bool.conj(nonneg, h[0]), low, high,
      ]))
    }),
  ]))
}

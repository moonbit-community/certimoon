// CompCert v3.18, backend/Stackingproof.v, function_epilogue_correct.
// See stacking_frame.mbt for the license.

///|
fn prove_stacking_epilogue() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let maps = "∀ j : \{op_injection_type}, ∀ ls : Linear_locset, ∀ ls0 : Linear_locset, ∀ rs : Mach_regset, "
  let ra_ty = "(Mach_function, Mach_code, Word[64]) -> Bool"
  let fe = stacking_env
  // Registers outside the function bounds already carry the caller's
  // values. The restore code only needs to reload the saved registers.
  lemma("stacking_epilogue_agree_unused", "∀ f : Linear_function, " + maps + (
    #|stacking_agree_regs(j, ls, rs) → stacking_agree_locs(f, ls, ls0) → stacking_agree_unused(f, j, ls0, rs)
  ), seq([
    rw([thm("stacking_agree_unused"), thm("stacking_agree_regs")]),
    op_meson([thm("stacking_agree_unused_reg")]),
  ]))
  lemma("stacking_epilogue_return_regs", maps + (
    #|∀ rs1 : Mach_regset, stacking_agree_regs(j, ls, rs) →
    #|(∀ r : Mreg, is_callee_save(r) → val_inject(j, ls0(R(r)), rs1(r))) →
    #|(∀ r : Mreg, !is_callee_save(r) → rs1(r) == rs(r)) →
    #|stacking_agree_regs(j, ltl_return_regs(ls0, ls), rs1)
  ), seq([
    rw([thm("stacking_agree_regs"), thm("ltl_return_regs")]),
    @tactics.repeat_tac(@tactics.strip_tac), @class.cond_cases_tac, op_meson([]),
  ]))
  let rev_max = @int.int_arith(tm("∀ x : Int, max(x, int_of_num(0)) == max(int_of_num(0), x)"))
  let link = "mach_fn_link_ofs(tf)"
  let retaddr = "mach_fn_retaddr_ofs(tf)"
  lemma("stacking_function_epilogue_correct", (
    $|∀ rao : \{ra_ty}, ∀ ge : Mach_genv, ∀ f : Linear_function, ∀ tf : Mach_function,
    #|stacking_transf_function(f) == OK(tf) →
    $|(∀ m' : Mem, ∀ j : \{op_injection_type}, ∀ sp' : Positive, ∀ ls : Linear_locset, ∀ ls0 : Linear_locset,
    #| ∀ pa : Val, ∀ ra : Val, ∀ p : Massert, ∀ m : Mem, ∀ rs : Mach_regset, ∀ sp : Positive, ∀ m1 : Mem,
    #| ∀ k : Mach_code, ∀ cs : List[Mach_stackframe], ∀ fb : Positive,
    #| m_pred(sepconj(stacking_frame_contents(f, j, sp', ls, ls0, pa, ra), sepconj(minjection(j, m), p)), m') →
    #| stacking_agree_regs(j, ls, rs) → stacking_agree_locs(f, ls, ls0) →
    $| j(sp) == SOME((sp', fe_stack_data(\{fe}))) →
    #| mem_free(m, sp, int_of_num(0), linear_fn_stacksize(f)) == SOME(m1) →
    #|  (∃ rs1 : Mach_regset, ∃ m1' : Mem,
    $|    mach_load_stack(m', Vptr(sp', integers_zero), tptr, \{link}) == SOME(pa) &&
    $|    mach_load_stack(m', Vptr(sp', integers_zero), tptr, \{retaddr}) == SOME(ra) &&
    #|    mem_free(m', sp', int_of_num(0), mach_fn_stacksize(tf)) == SOME(m1') &&
    #|    smallstep_star(mach_step(rao), ge,
    $|      Mach_State(cs, fb, Vptr(sp', integers_zero), stacking_restore_callee_save(\{fe}, k), rs, m'), NIL,
    #|      Mach_State(cs, fb, Vptr(sp', integers_zero), k, rs1, m')) &&
    #|    stacking_agree_regs(j, ltl_return_regs(ls0, ls), rs1) &&
    #|    agree_callee_save(ltl_return_regs(ls0, ls), ls0) &&
    #|    m_pred(sepconj(minjection(j, m1), p), m1')))
  ), seq([
    gens, @tactics.disch_then(ok => seq([gens, cminorgen_intros(5, h => {
      let tf = cminorgen_apply("stacking_unfold_transf_function", [ok])
      let frame = h[0]
      // The frame's second conjunct covers the two ranges surrounding the
      // injected data. Together these release the whole Mach allocation.
      let raw = @simp.rewrite_rule(@list.List([thm("stacking_frame_contents")]))(frame)
      let ranges = @simp.rewrite_rule(@list.List([stacking_assoc()]))(cminorgen_apply("mconj_proj2", [raw]))
      let freed = @simp.rewrite_rule(@list.List([thm("bounds_function_bounds_fields"), rev_max]))(
        cminorgen_apply("free_parallel_rule", [ranges, h[4], h[3]]))
      let unused = cminorgen_apply("stacking_epilogue_agree_unused", [h[1], h[2]])
      let restore = kildall_spec_at(thm("stacking_restore_callee_save_correct"), [
        "(rao : \{ra_ty})", "(ge : Mach_genv)",
      ])
      let restored = kildall_spec_at(@drule.match_mp(@drule.match_mp(restore)(frame))(unused),
        ["(k : Mach_code)", "(cs : List[Mach_stackframe])", "(fb : Positive)"])
      let rs1 = tm("(rs1 : Mach_regset)")
      let m1 = tm("(m1' : Mem)")
      @tactics.x_choose_then(m1)(release => @tactics.x_choose_then(rs1)(reload => {
        let out = @bool.conjuncts_rule(reload).to_array()
        let regs = cminorgen_apply("stacking_epilogue_return_regs", [h[1], out[1], out[2]])
        let caller = @bool.conjunct1(kildall_spec_at(thm("lineartyping_return_agree"),
          ["(ls : Linear_locset)", "(ls0 : Linear_locset)"]))
        seq([
          @tactics.exists_tac(rs1), @tactics.exists_tac(m1),
          rw([tf, thm("mach_fn_link_ofs"), thm("mach_fn_retaddr_ofs"), thm("mach_fn_stacksize"),
            cminorgen_apply("stacking_frame_get_parent", [frame]),
            cminorgen_apply("stacking_frame_get_retaddr", [frame]), release, out[0], regs, caller]),
        ])
      })(restored))(freed)
    })])),
  ]))
}

// CompCert v3.18, backend/Stackingproof.v. See stacking_states.mbt.
// Instructions that leave the call stack and the injection unchanged.

///|
fn stacking_continue(
  hs : Array[@kernel.Thm], tail : @kernel.Thm, regs : @kernel.Thm, locs : @kernel.Thm, mem : @kernel.Thm,
) -> @kernel.Thm raise {
  let h = (name : String) => stacking_hyp(hs, name)
  stacking_related(0, [
    h("stacking_match_stacks"), h("stacking_transf_function"), h("genv_find_funct_ptr"),
    regs, locs, h("inj_sp"), tail, mem,
  ])
}

///|
/// Invalidate the same caller-save registers on both sides. The Linear
/// slots and the Mach frame are unchanged by a register clobber.
fn stacking_clobber(
  hs : Array[@kernel.Thm], mem : @kernel.Thm, kind : String, args : Array[String],
) -> (@kernel.Thm, @kernel.Thm, @kernel.Thm) raise {
  let saved = kildall_spec_at(thm("stacking_destroyed_by_" + kind + "_caller_save"), args)
  let rl = @kernel.rand(@kernel.concl(saved))
  let no = @simp.rewrite_rule(@list.List([thm("stacking_no_callee_saves")]))(saved)
  let regs = cminorgen_apply("stacking_agree_regs_undef_regs", [stacking_hyp(hs, "stacking_agree_regs")])
  let locs = cminorgen_apply("stacking_agree_locs_undef_locs", [stacking_hyp(hs, "stacking_agree_locs"), no])
  let frame = cminorgen_apply("stacking_frame_undef_regs", [mem])
  (@bool.spec(rl, regs), locs, @bool.spec(rl, frame))
}

///|
fn stacking_step_branch(i : Int) -> @tactics.Tactic {
  g => {
    let hs = g.0.to_array().map(a => a.1)
    let h = (name : String) => stacking_hyp(hs, name)
    let apply = cminorgen_apply
    let taken = i == 9 || i == 10 || i == 12
    let tail = if taken {
      apply("stacking_find_label_tail", [h("linear_find_label")])
    } else {
      apply("is_tail_cons_left", [h("is_tail")])
    }
    let branch = if taken {
      [h("genv_find_funct_ptr"), apply("stacking_transl_find_label",
        [h("stacking_transf_function"), h("linear_find_label")])]
    } else { [] }
    let frame = h("m_pred")
    let regs = h("stacking_agree_regs")
    if i == 8 || i == 9 {
      let next = stacking_continue(hs, tail, regs, h("stacking_agree_locs"), frame)
      stacking_single(next, if i == 8 { 0 } else { 10 }, branch)(g)
    } else {
      let (rr, ll, mm) = if i == 12 {
        stacking_clobber(hs, frame, "jumptable", [])
      } else {
        stacking_clobber(hs, frame, "cond", ["(cond : Condition)"])
      }
      let next = stacking_continue(hs, tail, rr, ll, mm)
      if i == 12 {
        let reg = @bool.spec(@common.tm("(arg : Mreg)"), apply("stacking_agree_reg", [regs]))
        let int = @simp.rewrite_rule(@list.List([h("index"), thm("val_inject_int_l")]))(reg)
        stacking_single(next, 13, [int, h("list_nth_z")] + branch)(g)
      } else {
        let args = @bool.spec(@common.tm("(args : List[Mreg])"), apply("stacking_agree_reglist", [regs]))
        let mem = @simp.rewrite_rule(@list.List([thm("minjection_pred")]))(apply("sep_pick3", [frame]))
        let cond = apply("eval_condition_inject", [args, mem, h("eval_condition")])
        stacking_single(next, i + 1, [cond] + branch)(g)
      }
    }
  }
}

///|
/// A simplified load can refine Vundef. Only an undefined source value
/// could have injected into that intermediate result.
fn stacking_load_refinement() -> @kernel.Thm raise {
  let j = "∀ j : \{op_injection_type}, ∀ v : Val, "
  let undef = @tactics.prove(@common.tm(j + "val_inject(j, v, Vundef) → v == Vundef"),
    rw([thm("val_inject_cases"), @ind_types.distinctness("val")]))
  @tactics.prove(@common.tm(j + (
    #|∀ u : Val, ∀ w : Val, val_inject(j, v, u) → val_lessdef(u, w) → val_inject(j, v, w)
  )), seq([
    @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_then(inj => seq([
      rw([thm("val_lessdef_cases")]), @tactics.disch_then(@tactics.disj_cases_then2(
        eq => seq([rw([eq]), @tactics.accept_tac(inj)]),
        eq => {
          let source = @drule.match_mp(undef)(@simp.rewrite_rule(@list.List([eq]))(inj))
          rw([source, thm("val_inject_undef_l")])
        })),
    ])),
  ]))
}

///|
/// Make both register files and the current frame agree after an
/// operation or load writes its result.
fn stacking_write_result(
  hs : Array[@kernel.Thm], op : Bool, injected : @kernel.Thm, step : Array[@kernel.Thm],
) -> @tactics.Tactic raise {
  let apply = cminorgen_apply
  let tail = stacking_hyp(hs, "is_tail")
  let bound = stacking_bound(tail)
  let mem = stacking_hyp(hs, "m_pred")
  let (regs, locs, frame) = if op {
    stacking_clobber(hs, mem, "op", ["(op : Operation)"])
  } else {
    stacking_clobber(hs, mem, "load", ["(chunk : Memory_chunk)", "(addr : Addressing)"])
  }
  let r = @kernel.rand(@kernel.concl(bound))
  let v = @equal.lhand(@kernel.concl(injected))
  let rr = @bool.spec(r, apply("stacking_agree_regs_set_reg", [regs, injected]))
  let ll = @bool.spec(v, apply("stacking_agree_locs_set_reg", [locs, bound]))
  let mm = @bool.ispecl(@list.List([r, v]), apply("stacking_frame_set_reg", [frame]))
  let next = stacking_continue(hs, apply("is_tail_cons_left", [tail]), rr, ll, mm)
  stacking_single(next, if op { 4 } else { 5 }, step)
}

///|
fn stacking_step_memory(i : Int) -> @tactics.Tactic {
  g => {
    let hs = g.0.to_array().map(a => a.1)
    let h = (name : String) => stacking_hyp(hs, name)
    let apply = cminorgen_apply
    let frame = h("m_pred")
    let regs = h("stacking_agree_regs")
    let args = @bool.spec(@common.tm("(args : List[Mreg])"), apply("stacking_agree_reglist", [regs]))
    let memory = apply("sep_pick3", [frame])
    let rest = (a : @kernel.Thm) => apply("sep_proj2", [a])
    let globals = apply("globalenv_inject_preserves_globals", [rest(rest(rest(frame)))])
    let sym = apply("stacking_symbols_preserved", [h("stacking_match_prog")])
    let translated = (eval : String, trans : String, eq : @kernel.Thm) =>
      @simp.rewrite_rule(@list.List([
        @equal.gsym(apply(eval + "_preserved", [sym])), @equal.gsym(thm("stacking_transl_" + trans)),
      ]))(eq)
    let evaluate = [globals, h("inj_sp"), args]
    if i == 2 {
      let inj = @simp.rewrite_rule(@list.List([thm("minjection_pred")]))(memory)
      let result = apply("eval_operation_inject", evaluate + [inj, h("eval_operation")])
      stacking_choose(["(tv : Val)"], result, pair => {
        let (value, injected) = @bool.conj_pair(pair)
        stacking_write_result(hs, true, injected, [translated("eval_operation", "op", value)])
      })(g)
    } else {
      let address = apply("eval_addressing_inject", evaluate + [h("eval_addressing")])
      stacking_choose(["(ta : Val)"], address, pair => {
        let (value, injected) = @bool.conj_pair(pair)
        let addr = translated("eval_addressing", "addr", value)
        if i == 3 {
          let load = apply("loadv_parallel_rule", [memory, h("mem_loadv"), injected])
          stacking_choose(["(raw : Val)"], load, raw =>
            stacking_choose(["(tv : Val)"], apply("stacking_simplify_load_correct", [@bool.conjunct1(raw)]), simple => {
              let inj = rtlgen_apply(stacking_load_refinement(), [@bool.conjunct2(raw), @bool.conjunct2(simple)])
              stacking_write_result(hs, false, inj, [addr, @bool.conjunct1(simple)])
            }))
        } else {
          let src = @bool.spec(@common.tm("(src : Mreg)"), apply("stacking_agree_reg", [regs]))
          let store = apply("storev_parallel_rule", [stacking_swap(3, frame), h("mem_storev"), injected, src])
          stacking_choose(["(tm2 : Mem)"], store, post => {
            let (written, image) = @bool.conj_pair(post)
            let (rr, ll, mm) = stacking_clobber(hs, stacking_swap(3, image), "store",
              ["(chunk : Memory_chunk)", "(addr : Addressing)"])
            let next = stacking_continue(hs, apply("is_tail_cons_left", [h("is_tail")]), rr, ll, mm)
            stacking_single(next, 6, [addr, apply("stacking_simplify_store_correct", [written])])
          })
        }
      })(g)
    }
  }
}

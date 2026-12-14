// CompCert v3.18, backend/Stackingproof.v, Lgetstack and Lsetstack.
// See stacking_states.mbt for the license.

///|
/// Incoming slots belong to the caller. Mgetparam loads the back link
/// first, and the outgoing slot of that frame second.
fn stacking_step_slots(load : Bool) -> @tactics.Tactic raise {
  let tm = @common.tm
  let rewrite = (ths : Array[@kernel.Thm]) => @simp.rewrite_rule(@list.List(ths))
  let undef = [thm("ltl_undef_regs"), thm("mach_undef_regs")]
  let slot_case : (String) -> @tactics.Tactic = sl => g => {
    let hs = g.0.to_array().map(a => a.1)
    let fact = (name : String) => stacking_hyp(hs, name)
    let stacks = fact("stacking_match_stacks")
    let tr = fact("stacking_transf_function")
    let lookup = fact("genv_find_funct_ptr")
    let regs = fact("stacking_agree_regs")
    let locs = fact("stacking_agree_locs")
    let frame = fact("m_pred")
    let tail = fact("is_tail")
    let suffix = cminorgen_apply("is_tail_cons_left", [tail])
    let bound = stacking_bound(tail)
    let wt = fact("lineartyping_wt_state")
    let kind = if load { "getstack" } else { "setstack" }
    let slot = cminorgen_apply("lineartyping_wt_state_" + kind, [wt])
    let incoming = sl == "incoming"
    fn finish(
      rs : @kernel.Thm, ls : @kernel.Thm, sep : @kernel.Thm,
      index : Int, premises : Array[@kernel.Thm],
    ) -> @tactics.Tactic raise {
      let related = stacking_related(0, [stacks, tr, lookup, rs, ls, fact("inj_sp"), suffix, sep])
      stacking_single(related, index, premises)
    }
    if !load && incoming {
      let impossible = rewrite([thm("lineartyping_slot_writable")])(@bool.conjunct2(slot))
      seq([@tactics.mp_tac(impossible), rw([])])(g)
    } else if load {
      let (area, destination) = @bool.conj_pair(bound)
      let dst = @kernel.rand(@kernel.concl(destination))
      let read = if incoming {
        let param = @bool.conjunct1(rewrite([thm("lineartyping_slot_valid")])(slot))
        let arg = cminorgen_apply("incoming_slot_in_parameters", [param])
        let caller = cminorgen_apply("sep_proj1", [cminorgen_apply("sep_proj2", [frame])])
        let value = cminorgen_apply("stacking_get_caller_argument", [stacks, caller, arg])
        let eq = cminorgen_apply("stacking_agree_incoming", [locs, param])
        @equal.subs(@list.List([@equal.sym(eq)]), value)
      } else {
        cminorgen_apply("stacking_frame_get_" + sl, [frame, area, slot])
      }
      @tactics.choose_then(results => {
        let (loaded, injected) = @bool.conj_pair(results)
        let v = @basics.strip_comb(@kernel.concl(injected)).1.unsafe_nth(1)
        let (before_rs, before_ls, before_sep) = if incoming {
          let temp = tm("[temp_for_parent_frame]")
          let disposable = @tactics.prove(tm("!EX(is_callee_save, [temp_for_parent_frame])"),
            rw([@lists.thm("EX"), thm("temp_for_parent_frame"), thm("is_callee_save")]))
          (
            rewrite(undef)(@bool.spec(temp, cminorgen_apply("stacking_agree_regs_undef_regs", [regs]))),
            rewrite(undef)(cminorgen_apply("stacking_agree_locs_undef_locs", [locs, disposable])),
            rewrite(undef)(@bool.spec(temp, cminorgen_apply("stacking_frame_undef_regs", [frame]))),
          )
        } else {
          (regs, locs, frame)
        }
        let rs = @bool.spec(dst, cminorgen_apply("stacking_agree_regs_set_reg", [before_rs, injected]))
        let ls = @bool.spec(v, cminorgen_apply("stacking_agree_locs_set_reg", [before_ls, destination]))
        let sep = @bool.specl(@list.List([dst, v]), cminorgen_apply("stacking_frame_set_reg", [before_sep]))
        if incoming {
          let tf = cminorgen_apply("stacking_unfold_transf_function", [tr])
          let link = @simp.rewrite_conv(@list.List([tf, thm("mach_fn_link_ofs")]))(
            tm("mach_fn_link_ofs((tf : Mach_function))"))
          let back = @equal.subs(@list.List([@equal.sym(link)]), cminorgen_apply("stacking_frame_get_parent", [frame]))
          finish(rs, ls, sep, 3, [lookup, back, loaded])
        } else {
          finish(rs, ls, sep, 1, [loaded])
        }
      })(read)(g)
    } else {
      let (valid, writable) = @bool.conj_pair(slot)
      let kill = tm("destroyed_by_setstack((ty : Typ))")
      let disposable = rewrite([thm("stacking_no_callee_saves")])(
        @bool.spec(tm("(ty : Typ)"), thm("stacking_destroyed_by_setstack_caller_save")))
      let updated = @bool.spec(kill, cminorgen_apply("stacking_frame_undef_regs", [frame]))
      let value = @bool.spec(tm("(src : Mreg)"), cminorgen_apply("stacking_agree_reg", [regs]))
      let store = cminorgen_apply("stacking_frame_set_" + sl, [updated, bound, valid, value])
      let args = @basics.strip_comb(@kernel.concl(valid)).1.to_array()
      let v = @basics.strip_comb(@kernel.concl(value)).1.unsafe_nth(1)
      let before_rs = @bool.spec(kill, cminorgen_apply("stacking_agree_regs_undef_regs", [regs]))
      let before_ls = cminorgen_apply("stacking_agree_locs_undef_locs", [locs, disposable])
      let rs = @bool.specl(@list.List([args[1], args[2], args[3], v]),
        cminorgen_apply("stacking_agree_regs_set_slot", [before_rs]))
      let ls = @bool.specl(@list.List([args[2], args[3], v]),
        cminorgen_apply("stacking_agree_locs_set_slot", [before_ls, writable]))
      @tactics.choose_then(results => {
        let (stored, sep) = @bool.conj_pair(results)
        finish(rs, ls, sep, 2, [stored])
      })(store)(g)
    }
  }
  @tactics.thenl(kildall_split("(sl : Slot)", "slot"), @list.List(
    ["local", "incoming", "outgoing"].map(sl =>
      seq([subst_vars(), rw([thm("ltl_destroyed_by_getstack")] + undef), slot_case(sl)])),
  ))
}

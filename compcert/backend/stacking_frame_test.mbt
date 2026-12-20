// CompCert v3.18, backend/Stackingproof.v. See stacking_frame.mbt.
// Compose the function entry and exit theorems on two concrete frames.
// Between them, invalidate the registers saved by the prologue.

///|
fn stacking_run_frame(src : String, dest : String, clobbers : String) -> Unit raise {
  let tm = @common.tm
  let th = @compcert_backend.thm
  let seq = (ts : Array[@tactics.Tactic]) => @tactics.every(@list.List(ts))
  let rw = (rules : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(rules))
  let prove = (s : String, tac : @tactics.Tactic) => @tactics.prove(tm(s), tac) catch {
    e => raise Failure("Stacking fixture " + s + " " + e.to_string())
  }
  let at = (rule : @kernel.Thm, xs : Array[String]) => @bool.ispecl(@list.List(xs.map(tm)), rule)
  let apply = (rule : @kernel.Thm, premises : Array[@kernel.Thm]) => {
    let mut h = rule
    for premise in premises {
      h = @drule.match_mp(h)(premise)
    }
    h
  }
  fn choose(
    names : Array[String], h : @kernel.Thm, finish : @tactics.ThmTactic,
  ) -> @tactics.Tactic raise {
    fn bind_at(i : Int, fact : @kernel.Thm) -> @tactics.Tactic raise {
      if i == names.length() {
        finish(fact)
      } else {
        @tactics.x_choose_then(@common.tm(names[i]))(next => bind_at(i + 1, next))(fact)
      }
    }
    bind_at(0, h)
  }
  let ok = stacking_check_function(src, "OK(\{dest})")
  let rao = "(f : Mach_function) => (c : Mach_code) => (ofs : Word[64]) => F"
  let ge = "(genv_empty_genv(NIL) : Linear_genv)"
  let tge = "(genv_empty_genv(NIL) : Mach_genv)"
  let enter = @bool.mp(at(th("stacking_function_prologue_correct"), [rao, ge, tge, src, dest]), ok)
  let leave = @bool.mp(at(th("stacking_function_epilogue_correct"), [rao, tge, src, dest]), ok)
  let x = "Vint(word(42))"
  let y = "Vlong(word(99))"
  let parent = "Vlong(word(16))"
  let ra = "Vlong(word(32))"
  let j = "mem_flat_inj(XH)"
  let ls = "((l : Loc) => if l == R(R18) { \{x} } else { if l == R(F8) { \{y} } else { Vundef } })"
  let rs = "((r : Mreg) => \{ls}(R(r)))"
  let ls1 = "ltl_undef_regs(destroyed_at_function_entry, ltl_call_regs(\{ls}))"
  let rs1 = "mach_undef_regs(destroyed_at_function_entry, \{rs})"
  let split = @tactics.repeat_tac(@class.cond_cases_tac)
  let agree = prove("stacking_agree_regs(\{j}, \{ls}, \{rs})", seq([
    rw([th("stacking_agree_regs")]), @tactics.gen_tac, split,
    rw([th("val_inject_int_l"), th("val_inject_long_l"), th("val_inject_undef_l")]),
  ]))
  let caller = prove("agree_callee_save(\{ls}, \{ls})", rw([th("agree_callee_save")]))
  let args = prove("lineartyping_agree_outgoing_arguments(linear_fn_sig(\{src}), \{ls}, \{ls})",
    rw([th("lineartyping_agree_outgoing_arguments")]))
  let typed = prove("∀ r : Mreg, val_has_type(\{ls}(R(r)), mreg_type(r))", seq([
    @tactics.gen_tac, rw([@ind_types.injectivity("loc")]), split,
    @simp.asm_rewrite_tac(@list.List([th("mreg_type"), th("archi_ptr64"), th("val_has_type")])),
  ]))
  let ptr = (value : String) => prove("val_has_type(\{value}, tptr)",
    rw([th("tptr"), th("archi_ptr64"), th("val_has_type")]))
  // Allocate the Linear data block, then derive its matching free.
  let size = "linear_fn_stacksize(\{src})"
  let allocation = "mem_alloc(mem_empty, int_of_num(0), \{size})"
  let alloc = @equal.sym(@bool.ispec(tm(allocation), @pair.thm("PAIR")))
  let grant = @drule.match_mp(th("mem_perm_alloc_2"))(alloc)
  let source = "FST(\{allocation})"
  let block = "SND(\{allocation})"
  let range = prove("mem_range_perm(\{source}, \{block}, int_of_num(0), \{size}, Cur, Freeable)",
    rw([th("mem_range_perm"), grant]))
  let release = @drule.match_mp(th("mem_range_perm_free"))(range)
  let cs = "(NIL : List[Mach_stackframe])"
  let k = "(NIL : Mach_code)"
  let start = at(enter, [j, ls, ls, ls1, rs, rs1, "mem_empty", "mem_empty", source, block,
    parent, ra, cs, "XH", k, "sep_pure_assert(T)"])
  let ran = apply(start, [agree, caller, args, typed, @kernel.refl(tm(ls1)), @kernel.refl(tm(rs1)),
    alloc, ptr(parent), ptr(ra), stacking_empty_frame()])
  let used = "bounds_used_callee_save(bounds_function_bounds(\{src}))"
  let saves = prove("\{used} == (\{clobbers} : List[Mreg])", @tactics.conv_tac(stacking_eval([])))
  let within = prove((
    $|∀ r : Mreg, MEM(r, \{clobbers}) → bounds_mreg_within_bounds(bounds_function_bounds(\{src}), r)
  ), seq([rw([th("bounds_mreg_within_bounds"), saves]), @meson.asm_meson_tac(@list.List([]))]))
  let goal = (
    #|∃ out : Mach_regset, ∃ sp : Positive, ∃ m : Mem, ∃ mf : Mem,
    $|  out(R18) == \{x} && out(F8) == \{y} &&
    $|  mach_load_stack(m, Vptr(sp, integers_zero), tptr, mach_fn_link_ofs(\{dest})) == SOME(\{parent}) &&
    $|  mach_load_stack(m, Vptr(sp, integers_zero), tptr, mach_fn_retaddr_ofs(\{dest})) == SOME(\{ra}) &&
    $|  mem_free(m, sp, int_of_num(0), mach_fn_stacksize(\{dest})) == SOME(mf)
  )
  let entry_vars = [
    "(j' : (Positive) -> Option[(Positive, Int)])", "(saved : Mach_regset)", "(m2 : Mem)",
    "(sp : Positive)", "(m3 : Mem)", "(m4 : Mem)", "(m : Mem)",
  ]
  let run = prove(goal, choose(entry_vars, ran, result => {
    let h = @bool.conjuncts_rule(result).to_array()
    let undef = (name : String, fact : @kernel.Thm) =>
      @bool.spec(tm("(\{clobbers} : List[Mreg])"), @drule.match_mp(th(name))(fact))
    let frame = undef("stacking_frame_undef_regs", h[6])
    let regs = undef("stacking_agree_regs_undef_regs", h[4])
    let locs = apply(th("stacking_agree_locs_undef_regs"), [h[5], within])
    choose(["(released : Mem)"], release, free => {
      let exit = at(apply(leave, [frame, regs, locs, h[7], free]), [k, cs, "XH"])
      choose(["(out : Mach_regset)", "(mf : Mem)"], exit, post => {
        let r = @bool.conjuncts_rule(post).to_array()
        let read = (reg : String) => @simp.rewrite_rule(@list.List([
          th("ltl_return_regs"), th("is_callee_save"), @ind_types.injectivity("loc"),
          @ind_types.distinctness("mreg"), th("val_inject_int_l"), th("val_inject_long_l"),
        ]))(@bool.spec(tm(reg), @drule.match_mp(th("stacking_agree_reg"))(r[4])))
        seq([
          @tactics.exists_tac(tm("(out : Mach_regset)")), @tactics.exists_tac(tm("(sp : Positive)")),
          @tactics.exists_tac(tm("(m : Mem)")), @tactics.exists_tac(tm("(mf : Mem)")),
          rw([read("R18"), read("F8"), r[0], r[1], r[2]]),
        ])
      })
    })
  }))
  assert_true(@kernel.hyp(run).is_empty())
  assert_true(@kernel.frees(@kernel.concl(run)).is_empty())
}

///|
test "Stacking restores R18 and F8 after both are clobbered and frees the padded frame" {
  @compcert_backend.load()
  let (src, dest) = stacking_mixed_fixture()
  stacking_run_frame(src, dest, "[R18, F8]")
}

///|
test "Stacking enters and leaves the compiled helper without a saved register area" {
  @compcert_backend.load()
  stacking_run_frame(compiler_linear_functions(clean=true)[1], compiler_mach_functions()[1], "NIL")
}

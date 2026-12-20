// CompCert v3.18, riscV/Asmgenproof.v. See asmgen.mbt for the license.
// The function prologue allocates the stack, stores the caller's SP
// and return address, and advances across the CFI directive.

///|
fn prove_asmgen_entry_prologue() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let apply = cminorgen_apply
  let exec = asmgen_exec_instr_rules()
  let env = asmgen_exec_args
  let sp = "Vptr((stk : Positive), integers_zero)"
  let regs = asmgen_alloc_update(sp)
  let start = "Asm_Pallocframe(mach_fn_stacksize(f), mach_fn_link_ofs(f))"
  let save = "mem_storev(mptr, t1, val_offset_ptr(\{sp}, mach_fn_link_ofs(f)), sp) == SOME(t2)"
  let alloc = "mem_alloc(t0, int_of_num(0), mach_fn_stacksize(f)) == (t1, stk)"
  let inputs = env + "∀ f : Mach_function, ∀ rs : Asm_regset, ∀ sp : Val, ∀ stk : Positive, " +
    "∀ t0 : Mem, ∀ t1 : Mem, ∀ t2 : Mem, "
  let first = @tactics.prove(tm(inputs + (
    $|rs(Asm_IR(Asm_X2)) == sp → \{alloc} → \{save} →
    $|asm_exec_instr(ge, tf, \{start}, rs, t0) == Asm_Next(\{regs}, t2) &&
    $|\{regs}(Asm_PC) == val_offset_ptr(rs(Asm_PC), integers_one)
  )), seq([
    gens, cminorgen_intros(3, h => rw(h + exec + [
      @pair.thm("FST"), @pair.thm("SND"), thm("asmgen_nextinstr_pc"), thm("emap_set"),
      @equal.gsym(@ind_types.distinctness("asm_preg")),
    ])),
  ]))
  let cfi = @tactics.prove(tm(env + (
    #|∀ ofs : Word[32], ∀ tc : Asm_code, ∀ rs : Asm_regset, ∀ m : Mem,
    #|asmgen_exec_straight(ge, tf, CONS(Asm_Pcfi_rel_offset(ofs), tc), rs, m, tc, asm_nextinstr(rs), m)
  )), seq([
    gens, @tactics.match_mp_tac(@bool.conjunct1(thm("asmgen_exec_straight_rules"))),
    rw(exec + [thm("asmgen_nextinstr_pc")]),
  ]))
  let addr = ["(ge : Asm_genv)", "(tf : Asm_function)"]
  let ofs = "mach_fn_retaddr_ofs((f : Mach_function))"
  let directive = "ptrofs_to_int(\{ofs})"
  let tail = "CONS(Asm_Pcfi_rel_offset(\{directive}), (tc : Asm_code))"
  let store = kildall_spec_at(thm("asmgen_storeind_ptr_correct"), addr + [
    "Asm_X2", ofs, "Asm_X1", tail, regs, "(t2 : Mem)", "(t3 : Mem)",
  ])
  let defined = @tactics.prove(tm("!(\{sp} == Vundef)"), rw([@equal.gsym(@ind_types.distinctness("val"))]))
  lemma("asmgen_exec_prologue", inputs + (
    #|∀ t3 : Mem, ∀ tc : Asm_code, ∀ ms : Mach_regset, ∀ ra : Val,
    $|asm_fn_code(tf) == CONS(\{start}, asmgen_storeind_ptr(Asm_X1, Asm_X2, \{ofs}, \{tail})) →
    $|asmgen_agree(ms, sp, rs) → rs(Asm_IR(Asm_X1)) == ra → \{alloc} → \{save} →
    $|mem_storev(mptr, t2, val_offset_ptr(\{sp}, \{ofs}), ra) == SOME(t3) →
    #|(∃ out : Asm_regset,
    #| asmgen_exec_straight(ge, tf, asm_fn_code(tf), rs, t0, tc, out, t3) &&
    $| asmgen_agree(mach_undef_regs(destroyed_at_function_entry, ms), \{sp}, out) &&
    #| out(Asm_IR(Asm_X30)) == sp)
  ), seq([
    gens, cminorgen_intros(6, h => {
      let sp_val = @equal.sym(apply("asmgen_sp_val", [h[1]]))
      let alloc = rtlgen_apply(kildall_spec_at(first, addr), [sp_val, h[3], h[4]])
      let state = @bool.conjuncts_rule(apply("asmgen_allocframe_regs", [h[1], defined])).to_array()
      let save_ra = @simp.rewrite_rule(@list.List([
        state[2], state[3], h[2], h[5], @ind_types.distinctness("asm_ireg"),
      ]))(store)
      @tactics.x_choose_then(tm("(rs3 : Asm_regset)"))(proof => {
        let (prefix, keep) = @bool.conj_pair(proof)
        let last = kildall_spec_at(cfi, addr + [directive, "(tc : Asm_code)", "(rs3 : Asm_regset)", "(t3 : Mem)"])
        let run = apply("asmgen_exec_straight_step", [
          @bool.conjunct1(alloc), @bool.conjunct2(alloc), apply("asmgen_exec_straight_trans", [prefix, last]),
        ])
        let (agree, parent) = @bool.conj_pair(apply("asmgen_prologue_regs", [state[0], keep]))
        seq([
          @tactics.exists_tac(tm("asm_nextinstr((rs3 : Asm_regset))")), rw([h[0]]),
          @tactics.accept_tac(cminorgen_join([run, agree, @kernel.trans(parent, state[1])])),
        ])
      })(save_ra)
    }),
  ]))
}

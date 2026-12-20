// CompCert v3.18, riscV/Asmgenproof1.v, make_epilogue_correct.
// See asmgen.mbt for the license. A matching stack fixes the values
// read through a memory extension. Freeing the frame restores X2,
// leaves the return address in X1 and undefines scratch register X31.

///|
let asmgen_epilogue_args : String = asmgen_exec_args + asmgen_reloc + (
  #|∀ ge0 : Mach_genv, ∀ f : Mach_function, ∀ m : Mem, ∀ stk : Positive, ∀ soff : Word[64],
  #|∀ cs : List[Mach_stackframe], ∀ m' : Mem, ∀ ms : Mach_regset, ∀ rs : Asm_regset, ∀ k : Asm_code,
)

///|
let asmgen_epilogue_keep : String = (
  #|(∀ r : Asm_preg, !(r == Asm_PC) → !(r == Asm_IR(Asm_X1)) →
  #| !(r == Asm_IR(Asm_X2)) → !(r == Asm_IR(Asm_X31)) → rs'(r) == rs(r))
)

///|
fn prove_asmgen_freeframe() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let distinct = @ind_types.distinctness("asm_preg")
  let diff = @ind_types.distinctness("asm_ireg")
  let rules = [distinct, @equal.gsym(distinct), @ind_types.injectivity("asm_preg"), diff, @equal.gsym(diff)]
  let clear = tm((
    #|asm_nextinstr(emap_set(Asm_IR(Asm_X31), Vundef, emap_set(Asm_IR(Asm_X2),
    #| mach_parent_sp((cs : List[Mach_stackframe])), (rs : Asm_regset))))
  ))
  let one = @bool.conjunct1(thm("asmgen_exec_straight_rules"))
  let pair = @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))
  lemma("asmgen_freeframe", asmgen_epilogue_args + (
    #|mem_loadv(mptr, m, val_offset_ptr(Vptr(stk, soff), mach_fn_link_ofs(f))) == SOME(mach_parent_sp(cs)) →
    #|mem_free(m, stk, int_of_num(0), mach_fn_stacksize(f)) == SOME(m') →
    #|asmgen_agree(ms, Vptr(stk, soff), rs) → asmgen_match_stack(reloc, ge0, cs) →
    #| (∃ rs' : Asm_regset,
    #|   asmgen_exec_straight(ge, tf, CONS(Asm_Pfreeframe(mach_fn_stacksize(f), mach_fn_link_ofs(f)), k),
    #|     rs, m, k, rs', m') && asmgen_agree(ms, mach_parent_sp(cs), rs') &&
    #|   rs'(Asm_IR(Asm_X1)) == rs(Asm_IR(Asm_X1)) && rs'(Asm_IR(Asm_X2)) == mach_parent_sp(cs) &&
    $|   \{asmgen_epilogue_keep})
  ), seq([
    gens, cminorgen_intros(4, h => {
      let sp = cminorgen_apply("asmgen_agree_sp", [h[2]])
      let loaded = cminorgen_apply("asmgen_parent_sp_def", [h[3]])
      let agree = cminorgen_apply("asmgen_agree_change_sp", [h[2], loaded])
      let run = seq([
        @tactics.match_mp_tac(one), rw(asmgen_exec_instr_rules() + [
          sp, h[0], h[1], thm("asmgen_nextinstr_pc"), thm("emap_set"),
        ] + rules),
      ])
      let same = seq([
        @tactics.match_mp_tac(thm("asmgen_agree_nextinstr")),
        @tactics.match_mp_tac(pair(thm("asmgen_agree_set_other"))),
        rw([agree, thm("asm_data_preg")]),
      ])
      let rest = seq([
        rw([thm("asm_nextinstr"), thm("emap_set")] + rules),
        @tactics.repeat_tac(@tactics.strip_tac), kildall_asm_rw([]),
      ])
      seq([
        @tactics.exists_tac(clear), @tactics.thenl(@tactics.conj_tac, @list.List([
          run, @tactics.thenl(@tactics.conj_tac, @list.List([same, rest])),
        ])),
      ])
    }),
  ]))
}

///|
fn prove_asmgen_epilogue() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let stack = "asmgen_match_stack(reloc, ge0, cs)"
  let state = ["(ge : Asm_genv)", "(tf : Asm_function)"]
  let data = @tactics.prove(tm((
    #|∀ rs1 : Asm_regset, ∀ rs : Asm_regset,
    #|(∀ r : Asm_preg, !(r == Asm_PC) → !(r == Asm_IR(Asm_X31)) → !(r == Asm_IR(Asm_X1)) → rs1(r) == rs(r)) →
    #| (∀ r : Asm_preg, asm_data_preg(r) → rs1(r) == rs(r))
  )), seq([
    gens, @tactics.disch_then(h => seq([
      gens, @tactics.disch_then(hr => {
        let diff = cminorgen_apply("asmgen_data_diff", [hr])
        let keep = @bool.spec(tm("(r : Asm_preg)"), h)
        let facts = ["Asm_PC", "Asm_IR(Asm_X31)", "Asm_IR(Asm_X1)"].map(r => {
          let clear = @tactics.prove(tm("!asm_data_preg(\{r})"), rw([thm("asm_data_preg")]))
          @drule.match_mp(diff)(clear)
        })
        @tactics.accept_tac(rtlgen_apply(keep, facts))
      }),
    ])),
  ]))
  let sp = "Vptr((stk : Positive), (soff : Word[64]))"
  let link = "mach_fn_link_ofs((f : Mach_function))"
  let ra = "mach_fn_retaddr_ofs((f : Mach_function))"
  let pop = "CONS(Asm_Pfreeframe(mach_fn_stacksize((f : Mach_function)), \{link}), (k : Asm_code))"
  let load = kildall_spec_at(thm("asmgen_loadind_ptr_correct"), state + [
    "Asm_X2", ra, "Asm_X1", pop, "(rs : Asm_regset)", "(t : Mem)", "mach_parent_ra((cs : List[Mach_stackframe]))",
  ])
  let free = kildall_spec_at(thm("asmgen_freeframe"), state + [
    "(reloc : (Positive) -> Bool)", "(ge0 : Mach_genv)", "(f : Mach_function)", "(t : Mem)",
    "(stk : Positive)", "(soff : Word[64])", "(cs : List[Mach_stackframe])", "(t' : Mem)",
    "(ms : Mach_regset)", "(rs1 : Asm_regset)", "(k : Asm_code)",
  ])
  let safe = @tactics.prove(tm("!(Asm_X2 == Asm_X31)"), rw([@ind_types.distinctness("asm_ireg")]))
  let same = @bool.conjunct1(thm("val_lessdef_rules"))
  lemma("asmgen_make_epilogue_correct", asmgen_epilogue_args + (
    #|∀ t : Mem,
    #|mach_load_stack(m, Vptr(stk, soff), tptr, mach_fn_link_ofs(f)) == SOME(mach_parent_sp(cs)) →
    #|mach_load_stack(m, Vptr(stk, soff), tptr, mach_fn_retaddr_ofs(f)) == SOME(mach_parent_ra(cs)) →
    #|mem_free(m, stk, int_of_num(0), mach_fn_stacksize(f)) == SOME(m') →
    $|asmgen_agree(ms, Vptr(stk, soff), rs) → mem_extends(m, t) → \{stack} →
    #| (∃ rs' : Asm_regset, ∃ t' : Mem,
    #|   asmgen_exec_straight(ge, tf, asmgen_make_epilogue(f, k), rs, t, k, rs', t') &&
    #|   asmgen_agree(ms, mach_parent_sp(cs), rs') && mem_extends(m', t') &&
    #|   rs'(Asm_IR(Asm_X1)) == mach_parent_ra(cs) && rs'(Asm_IR(Asm_X2)) == mach_parent_sp(cs) &&
    $|   \{asmgen_epilogue_keep})
  ), seq([
    rw([thm("mach_load_stack"), thm("chunk_of_Tptr"), thm("asmgen_make_epilogue")]),
    gens, cminorgen_intros(6, h => {
      let read = (which : Int, name : String, ofs : String, finish : @tactics.ThmTactic) => {
        let addr = tm("val_offset_ptr(\{sp}, \{ofs})")
        let ext = cminorgen_apply("mem_loadv_extends", [h[4], h[which], @bool.spec(addr, same)])
        @tactics.x_choose_then(tm("(saved_\{name} : Val)"))(pair => {
          let exact = cminorgen_apply("asmgen_lessdef_parent_" + name, [h[5], @bool.conjunct2(pair)])
          finish(@simp.rewrite_rule(@list.List([exact]))(@bool.conjunct1(pair)))
        })(ext)
      }
      let freed = cminorgen_apply("mem_free_parallel_extends", [h[4], h[2]])
      read(0, "sp", link, parent => read(1, "ra", ra, saved => {
        let address = @simp.rewrite_rule(@list.List([cminorgen_apply("asmgen_sp_val", [h[3]])]))(saved)
        let loaded = @bool.mp(@bool.mp(load, address), safe)
        stacking_choose(["(t' : Mem)"], freed, mem =>
          stacking_choose(["(rs1 : Asm_regset)"], loaded, regs => {
            let a = @bool.conjuncts_rule(regs).to_array()
            let kept = @drule.match_mp(data)(a[2])
            let agree = cminorgen_apply("asmgen_agree_exten", [h[3], kept])
            let done = rtlgen_apply(free, [parent, @bool.conjunct1(mem), agree, h[5]])
            stacking_choose(["(rs' : Asm_regset)"], done, result => {
              let b = @bool.conjuncts_rule(result).to_array()
              let run = cminorgen_apply("asmgen_exec_straight_trans", [a[0], b[0]])
              seq([
                @tactics.exists_tac(tm("(rs' : Asm_regset)")), @tactics.exists_tac(tm("(t' : Mem)")),
                rw([run, b[1], @bool.conjunct2(mem), b[2], a[1], b[3]]),
                op_meson([a[2], b[4]]),
              ])
            })
          }))
      }))
    }),
  ]))
}

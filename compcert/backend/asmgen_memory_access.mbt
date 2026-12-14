// CompCert v3.18, riscV/Asmgenproof1.v, stack and general memory accesses.
// Copyright INRIA. See asmgen.mbt for the license.

///|
let asmgen_mem_pick : String = "∃ mk : (Asm_ireg, Asm_offset) -> Asm_instruction, "

///|
/// A successful stack access chooses an instruction of the expected
/// chunk and register class. In particular, Tany64 accepts both classes.
fn prove_asmgen_stack_access() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let shape = [@ind_types.distinctness("res"), @ind_types.injectivity("res")]
  let exec = [thm("chunk_of_type")] + asmgen_exec_instr_rules()
  let safe = @simp.rewrite_rule(@list.List([thm("asmgen_preg_of_not_X31"), thm("asmgen_preg_of_not_PC")]))
  let params = ["(ge : Asm_genv)", "(tf : Asm_function)", "(m : Mem)"]
  for load in [true, false] {
    let reg = if load { "dst" } else { "src" }
    let name = if load { "load" } else { "store" }
    let ind = "asmgen_" + name + "ind"
    let r = "asm_preg_of(\{reg})"
    let chunk = "chunk_of_type(ty)"
    let tr = if load { "(base, ofs, ty, dst, k)" } else { "(src, base, ofs, ty, k)" }
    let args = asmgen_base_offset + "∀ ty : Typ, ∀ \{reg} : Mreg, ∀ k : Asm_code, ∀ c : Asm_code, "
    let translation = ind + tr + " == OK(c) → "
    let sound = @tactics.prove(tm(asmgen_exec_args + "∀ m : Mem, " + args + translation + "(" +
      asmgen_mem_pick + "c == " + asmgen_mem_indexed + " && " + asmgen_mem_instr(load, r, chunk) + ")"),
      seq([
        gens, rw([thm(ind)]), cases_on("ty", "Typ", "typ"),
        @tactics.struct_cases_tac(@bool.spec(tm("asm_preg_of((\{reg} : Mreg))"), @ind_types.cases("asm_preg"))),
        rw(shape), @tactics.disch_then(eq => {
          let mk = @basics.strip_comb(@equal.lhs(@kernel.concl(eq))).1.unsafe_nth(0)
          seq([@tactics.exists_tac(mk), rw([eq] + exec)])
        }),
      ]))
    let choose = kildall_spec_at(sound, params)
    lemma(ind + "_correct", asmgen_exec_args + args + asmgen_mem_regs + asmgen_mem_value(load) +
      translation + asmgen_mem_action(load, chunk, asmgen_mem_addr, r) + " → !(base == Asm_X31) → " +
      asmgen_mem_run(load, "c", r), seq([
        gens, cminorgen_intros(3, h => @tactics.choose_then(pair => {
          let (code, step) = @bool.conj_pair(pair)
          let ok = cminorgen_apply("asmgen_indexed_" + name + "_access_correct", [step, h[1], h[2]])
          seq([rw([code]), @tactics.match_accept_tac(safe(ok))])
        })(@drule.match_mp(choose)(h[0]))),
      ]))
  }
}

///|
let asmgen_mem_tr : String = "asmgen_transl_memory_access(mk, addr, args, k) == OK(c) → "

///|
let asmgen_mem_eval : String =
  "eval_addressing(ge, rs(Asm_IR(Asm_X2)), addr, MAP(rs, MAP(asm_preg_of, args))) == SOME(a) → "

///|
let asmgen_mem_code : String = "∀ k : Asm_code, ∀ c : Asm_code, "

///|
fn prove_asmgen_transl_memory() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let updates = asmgen_mem_updates()
  let mk = asmgen_exec_args + asmgen_memory_ctor
  let sym = "(id : Positive), (ofs : Word[64])"
  let target = "asm_nextinstr(emap_set(Asm_IR(Asm_X31), asm_high_half((ge : Asm_genv), \{sym}), (rs : Asm_regset)))"
  let global_code = "CONS(Asm_Ploadsymbol_high(Asm_X31, id, ofs), CONS(mk(Asm_X31, Asm_Ofslow(id, ofs)), k))"
  let symbol = @tactics.prove(tm(mk + "∀ id : Positive, ∀ ofs : Word[64], ∀ k : Asm_code, " + asmgen_mem_regs +
    asmgen_mem_prefix(global_code, "genv_symbol_address(ge, id, ofs)")), seq([
      gens, asmgen_mem_witness("Asm_X31", "Asm_Ofslow(\{sym})", target),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([
          @tactics.match_mp_tac(thm("asmgen_exec_straight_opt_intro")),
          @tactics.match_mp_tac(@bool.conjunct1(thm("asmgen_exec_straight_rules"))),
          rw(asmgen_exec_instr_rules() + updates),
        ]),
        seq([@tactics.repeat_tac(@tactics.strip_tac), kildall_asm_rw(updates + [thm("asm_low_high_half")])]),
      ])),
    ]))
  let indexed = thm("asmgen_indexed_memory_access_correct")
  let trivial = [@ind_types.distinctness("res"), @ind_types.injectivity("res"),
    @ind_types.distinctness("option"), @ind_types.injectivity("option")]
  lemma("asmgen_transl_memory_access_correct", mk + asmgen_addr_args + asmgen_mem_code + asmgen_mem_regs +
    "∀ a : Val, " + asmgen_mem_tr + asmgen_mem_eval + asmgen_mem_prefix("c", "a"), seq([
      gens, cases_on("addr", "Addressing", "addressing"), asmgen_arg_shapes(),
      rw(trivial + [thm("asmgen_transl_memory_access"), thm("eval_addressing"),
        thm("eval_addressing_with_symbols"), @lists.thm("MAP")]),
      cminorgen_intros(2, h => {
        let addr = @tactics.subst1_tac(@equal.sym(h[1]))
        if tailcall_head("bind", @equal.lhs(@kernel.concl(h[0]))) {
          cminorgen_binds(1, h[0], (first, last) => {
            let code = @simp.rewrite_rule(@list.List(trivial))(last)
            let reg = cminorgen_apply("asmgen_ireg_of_eq", [first[0]])
            let safe = cminorgen_apply("asmgen_ireg_of_not_X31'", [first[0]])
            seq([
              addr, @tactics.subst1_tac(@equal.sym(code)), rw([reg]),
              @tactics.match_mp_tac(indexed), @tactics.accept_tac(safe),
            ])
          })
        } else {
          seq([
            addr, @tactics.subst1_tac(@equal.sym(h[0])),
            @tactics.first(@list.List([
              @tactics.match_accept_tac(symbol), @tactics.match_mp_tac(indexed),
            ])),
            rw([@ind_types.distinctness("asm_ireg")]),
          ])
        }
      }),
    ]))
}

///|
fn prove_asmgen_transl_access() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ready = kildall_spec_at(thm("asmgen_transl_memory_access_correct"), ["(ge : Asm_genv)", "(tf : Asm_function)"])
  let head = asmgen_exec_args + "∀ chunk : Memory_chunk, " + asmgen_memory_ctor + asmgen_addr_args + asmgen_mem_code
  for load in [true, false] {
    let name = if load { "load" } else { "store" }
    let r = if load { "rd" } else { "r1" }
    let safe = if load { "" } else { "!(r1 == Asm_IR(Asm_X31)) → " }
    lemma("asmgen_transl_" + name + "_access_correct", head + "∀ \{r} : Asm_preg, " + asmgen_mem_regs +
      "∀ a : Val, " + asmgen_mem_value(load) + asmgen_mem_instr(load, r, "chunk") + " → " +
      asmgen_mem_tr + asmgen_mem_eval + asmgen_mem_action(load, "chunk", "a", r) + " → " +
      "!(\{r} == Asm_PC) → " + safe + asmgen_mem_run(load, "c", r), seq([
        gens, cminorgen_intros(if load { 5 } else { 6 }, h => {
          let prefix = @bool.spec(@common.tm("(m : Mem)"), rtlgen_apply(ready, [h[1], h[2]]))
          asmgen_mem_finish(load, prefix, h[0], h[3], if load { [h[4]] } else { [h[4], h[5]] })
        }),
      ]))
  }
}

///|
/// Recover the register conversion and instruction selected by the
/// translator, then apply the corresponding address-mode lemma.
fn prove_asmgen_transl_load_store() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let safe = @simp.rewrite_rule(@list.List([thm("asmgen_preg_of_not_X31"), thm("asmgen_preg_of_not_PC")]))
  let params = ["(ge : Asm_genv)", "(tf : Asm_function)", "(m : Mem)"]
  for load in [true, false] {
    let reg = if load { "dst" } else { "src" }
    let name = if load { "asmgen_transl_load" } else { "asmgen_transl_store" }
    let r = "asm_preg_of(\{reg})"
    let args = "∀ chunk : Memory_chunk, " + asmgen_addr_args + "∀ \{reg} : Mreg, " + asmgen_mem_code
    let tr = name + "(chunk, addr, args, \{reg}, k) == OK(c) → "
    let sound = @tactics.prove(tm(asmgen_exec_args + "∀ m : Mem, " + args + tr + "(" +
      asmgen_mem_pick + "asmgen_transl_memory_access(mk, addr, args, k) == OK(c) && " +
      asmgen_mem_instr(load, r, "chunk") + ")"), seq([
        gens, cases_on("chunk", "Memory_chunk", "memory_chunk"),
        rw([thm(name), @ind_types.distinctness("res")]),
        @tactics.disch_then(h => cminorgen_binds(1, h, (first, last) => {
          let mk = @basics.strip_comb(@equal.lhs(@kernel.concl(last))).1.unsafe_nth(0)
          let fn_name = if tailcall_head("asmgen_ireg_of", @equal.lhs(@kernel.concl(first[0]))) {
            "asmgen_ireg_of_eq"
          } else {
            "asmgen_freg_of_eq"
          }
          let reg_eq = cminorgen_apply(fn_name, first)
          seq([@tactics.exists_tac(mk), rw([last, reg_eq] + asmgen_exec_instr_rules())])
        })),
      ]))
    let choose = kildall_spec_at(sound, params)
    lemma(name + "_correct", asmgen_exec_args + args + asmgen_mem_regs + "∀ a : Val, " +
      asmgen_mem_value(load) + tr + asmgen_mem_eval + asmgen_mem_action(load, "chunk", "a", r) + " → " +
      asmgen_mem_run(load, "c", r), seq([
        gens, cminorgen_intros(3, h => @tactics.choose_then(pair => {
          let (code, step) = @bool.conj_pair(pair)
          let ok = cminorgen_apply(name + "_access_correct", [step, code, h[1], h[2]])
          @tactics.match_accept_tac(safe(ok))
        })(@drule.match_mp(choose)(h[0]))),
      ]))
  }
}

///|
fn prove_asmgen_memory_access() -> Unit raise {
  prove_asmgen_stack_access()
  prove_asmgen_transl_memory()
  prove_asmgen_transl_access()
  prove_asmgen_transl_load_store()
}

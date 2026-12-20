// CompCert v3.18, riscV/Asmgenproof.v, memory-access label lemmas.
// See asmgen.mbt for the license.

///|
// Distinguish the argument shapes used by addressing modes and operations.
fn asmgen_arg_shapes() -> @tactics.Tactic raise {
  let ty = "List[Mreg]"
  let shape = @tactics.prove(@common.tm((
    #|∀ args : List[Mreg], args == NIL || (∃ x : Mreg, args == CONS(x, NIL)) ||
    #|  (∃ x : Mreg, ∃ y : Mreg, args == CONS(x, CONS(y, NIL))) ||
    #|  (∃ x : Mreg, ∃ y : Mreg, ∃ z : Mreg, ∃ tl : List[Mreg], args == CONS(x, CONS(y, CONS(z, tl))))
  )), seq([
    @tactics.gen_tac, cases_on("args", ty, "list"), rw([]),
    cases_on("a1", ty, "list"), rw([]), cases_on("a1'", ty, "list"), rw([]), op_meson([]),
  ]))
  @tactics.struct_cases_tac(@bool.spec(@common.tm("(args : List[Mreg])"), shape))
}

///|
fn prove_asmgen_memory() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mk = asmgen_memory_ctor
  let base = asmgen_base_offset
  let addr = asmgen_addr_args
  let k = "∀ k : Asm_code, "
  let result = k + "∀ c : Asm_code, "
  let tail = " == OK(c) → asmgen_tail_nolabel(k, c)"
  let clean = "(∀ r : Asm_ireg, ∀ o : Asm_offset, asmgen_nolabel(mk(r, o)))"
  let nolabel = thm("asmgen_nolabel")
  let cons = @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(thm("asmgen_tail_nolabel_cons"))
  let prefix = seq([
    @tactics.repeat_tac(@tactics.first(@list.List([@tactics.match_mp_tac(cons), @tactics.conj_tac]))),
    @tactics.first(@list.List([
      @tactics.first_assum(h => @tactics.match_accept_tac(h)),
      rw([nolabel, thm("asmgen_tail_nolabel_refl")]),
    ])),
  ])
  let immediate = "asmgen_make_immed64(ptrofs_to_int64((ofs : Word[64])))"
  lemma("asmgen_indexed_memory_access_label", mk + base + k + (
    $|\{clean} → asmgen_tail_nolabel(k, asmgen_indexed_memory_access(mk, base, ofs, k))
  ), seq([
    gens, @tactics.disch_tac, rw([thm("asmgen_indexed_memory_access")]),
    @tactics.struct_cases_tac(@bool.spec(tm(immediate), @ind_types.cases("asmgen_immed64"))),
    rw([]), prefix,
  ]))
  let indexed = thm("asmgen_indexed_memory_access_label")
  let trivial = [@ind_types.distinctness("res"), @ind_types.injectivity("res")]
  let indirect = (name : String, reg : String) => seq([
    gens, rw([thm("asmgen_" + name)]), cases_on("ty", "Typ", "typ"),
    @tactics.struct_cases_tac(@bool.spec(tm("asm_preg_of((\{reg} : Mreg))"), @ind_types.cases("asm_preg"))),
    rw(trivial), @tactics.disch_then(eq => @tactics.subst1_tac(@equal.sym(eq))),
    @tactics.match_mp_tac(indexed), rw([nolabel]),
  ])
  lemma("asmgen_loadind_label", base + "∀ ty : Typ, ∀ dst : Mreg, " + result +
    "asmgen_loadind(base, ofs, ty, dst, k)" + tail, indirect("loadind", "dst"))
  lemma("asmgen_storeind_label", "∀ src : Mreg, " + base + "∀ ty : Typ, " + result +
    "asmgen_storeind(src, base, ofs, ty, k)" + tail, indirect("storeind", "src"))
  let ptr = seq([
    gens, rw([thm("asmgen_loadind_ptr"), thm("asmgen_storeind_ptr")]),
    @tactics.match_mp_tac(indexed), rw([nolabel]),
  ])
  lemma("asmgen_loadind_ptr_label", base + "∀ dst : Asm_ireg, " + k +
    "asmgen_tail_nolabel(k, asmgen_loadind_ptr(base, ofs, dst, k))", ptr)
  lemma("asmgen_storeind_ptr_label", "∀ src : Asm_ireg, " + base + k +
    "asmgen_tail_nolabel(k, asmgen_storeind_ptr(src, base, ofs, k))", ptr)
  let access = "asmgen_transl_memory_access(mk, addr, args, k)"
  lemma("asmgen_transl_memory_access_label", mk + addr + result + clean + " → " + access + tail, seq([
    gens, @tactics.disch_tac, cases_on("addr", "Addressing", "addressing"), asmgen_arg_shapes(),
    rw([thm("asmgen_transl_memory_access"), @ind_types.distinctness("res")]),
    @tactics.disch_then(h => {
      let finish = (eq : @kernel.Thm) => {
        let value = @simp.rewrite_rule(@list.List(trivial))(eq)
        @tactics.subst1_tac(@equal.sym(value))
      }
      if tailcall_head("bind", @equal.lhand(@kernel.concl(h))) {
        cminorgen_binds(1, h, (_, eq) => finish(eq))
      } else {
        finish(h)
      }
    }),
    @tactics.first(@list.List([
      seq([@tactics.match_mp_tac(indexed), @tactics.first_assum(h => @tactics.accept_tac(h))]), prefix,
    ])),
  ]))
  let translated = @tactics.prove(tm(mk + addr + result + access + " == OK(c) → " + clean +
    " → asmgen_tail_nolabel(k, c)"), seq([
    gens, cminorgen_intros(2, h =>
      @tactics.accept_tac(cminorgen_apply("asmgen_transl_memory_access_label", [h[1], h[0]]))),
  ]))
  for (name, reg) in [("asmgen_transl_load", "dst"), ("asmgen_transl_store", "src")] {
    lemma(name + "_label", "∀ chunk : Memory_chunk, " + addr + "∀ \{reg} : Mreg, " + result +
      "\{name}(chunk, addr, args, \{reg}, k)" + tail, seq([
        gens, cases_on("chunk", "Memory_chunk", "memory_chunk"),
        rw([thm(name), @ind_types.distinctness("res")]),
        @tactics.disch_then(h => cminorgen_binds(1, h, (_, access) =>
          @tactics.match_mp_tac(@drule.match_mp(translated)(access)))),
        rw([nolabel]),
      ]))
  }
}

// CompCert v3.18, riscV/Asmgenproof.v, preservation of labels.
// See asmgen.mbt for the license. Only Mlabel introduces a label.
// The continuation after Mlabel is translated with ep = false, so
// its code is independent of the path by which the label is reached.

///|
fn prove_asmgen_instr_label() -> Unit raise {
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let k = "∀ k : Asm_code, "
  let instr = asmgen_reloc + asmgen_function +
    "∀ i : Mach_instruction, ∀ ep : Bool, " + k +
    "∀ c : Asm_code, asmgen_transl_instr(reloc, f, i, ep, k) == OK(c) → "
  let cases = cases_on("i", "Mach_instruction", "mach_instruction")
  let ok = @ind_types.injectivity("res")
  let tail = asmgen_tail_tac()
  lemma("asmgen_make_epilogue_label", asmgen_function + k +
    "asmgen_tail_nolabel(k, asmgen_make_epilogue(f, k))",
    seq([gens, rw([thm("asmgen_make_epilogue")]), tail]))
  let apply = (name : String) => @tactics.disch_then(h =>
    @tactics.accept_tac(cminorgen_apply("asmgen_" + name + "_label", [h])))
  let done = seq([
    rw([ok]), @tactics.disch_then(eq => @tactics.subst1_tac(@equal.sym(eq))), tail,
  ])
  let reg = @tactics.disch_then(h => cminorgen_binds(1, h, (_, eq) =>
    seq([@tactics.mp_tac(eq), done])))
  let call = @tactics.thenl(seq([
    cases_on("a1", "Sum[Mreg, Positive]", "sum"), rw([]),
  ]), @list.List([reg, done]))
  let param = @tactics.disch_then(h => cminorgen_binds(1, h, (facts, eq) => {
    let load = cminorgen_apply("asmgen_loadind_label", [facts[0]])
    seq([
      @tactics.mp_tac(eq), @class.cond_cases_tac, rw([ok]),
      @tactics.disch_then(h => @tactics.subst1_tac(@equal.sym(h))),
      @tactics.try_tac(@tactics.match_mp_tac(cminorgen_apply("asmgen_tail_nolabel_trans", [
        @bool.specl(@list.List([
          @common.tm("Asm_X2"), @common.tm("mach_fn_link_ofs((f : Mach_function))"),
          @common.tm("Asm_X30"), @kernel.rand(@kernel.concl(load)),
        ]), thm("asmgen_loadind_ptr_label")),
      ]))), @tactics.accept_tac(load),
    ])
  }))
  lemma("asmgen_transl_instr_label", instr + (
    #|(match i { Mach_Mlabel(lbl) => c == CONS(Asm_Plabel(lbl), k); other => asmgen_tail_nolabel(k, c) })
  ), seq([
    gens, @tactics.thenl(seq([cases, rw([thm("asmgen_transl_instr")])]), @list.List([
      apply("loadind"), apply("storeind"), stage("getparam", param),
      apply("transl_op"), apply("transl_load"), apply("transl_store"),
      stage("call", call), stage("tailcall", call), done, seq([rw([ok]), op_meson([])]),
      done, apply("transl_cbranch"), reg, done,
    ])),
  ]))
  let split = seq([
    gens, @tactics.disch_then(h => @tactics.mp_tac(cminorgen_apply("asmgen_transl_instr_label", [h]))),
    cases, rw([thm("asmgen_tail_nolabel"), thm("mach_is_label")]),
  ])
  lemma("asmgen_transl_instr_tail", instr + "is_tail(k, c)", seq([
    split, op_meson(@bool.conjuncts_rule(thm("is_tail_rules")).to_array()),
  ]))
  lemma("asmgen_transl_instr_label'", "∀ lbl : Positive, " + instr + (
    #|asmgen_find_label(lbl, c) == (if mach_is_label(lbl, i) { SOME(k) } else { asmgen_find_label(lbl, k) })
  ), seq([
    split, @tactics.repeat_tac(@tactics.strip_tac), subst_vars(),
    kildall_asm_rw([thm("asmgen_find_label"), thm("asm_is_label")]),
  ]))
}

///|
fn prove_asmgen_labels() -> Unit raise {
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let label = "∀ lbl : Positive, "
  let lbl = @common.tm("(lbl : Positive)")
  let result = (c : String, tc : String) => (
    $|(match mach_find_label(lbl, \{c}) {
    $|  NONE => asmgen_find_label(lbl, \{tc}) == NONE;
    $|  SOME(c') => (∃ tc' : Asm_code, asmgen_find_label(lbl, \{tc}) == SOME(tc') &&
    #|    asmgen_transl_code(reloc, f, c', F) == OK(tc'))
    #|})
  )
  let code = thm("asmgen_transl_code")
  let find = thm("mach_find_label")
  let ok = @ind_types.injectivity("res")
  let first = seq([
    rw([code, ok]), gens, @tactics.disch_then(eq => rw([@equal.sym(eq), find, thm("asmgen_find_label")])),
  ])
  let later = @tactics.pop_assum(ih => seq([
    rw([code]), gens, @tactics.disch_then(h => cminorgen_binds(1, h, (facts, instr) => {
      let jump = @drule.match_mp(@bool.spec(lbl, thm("asmgen_transl_instr_label'")))(instr)
      let check = @bool.specl(@list.List([lbl, @common.tm("(h : Mach_instruction)")]),
        thm("mach_is_label_correct"))
      let here = seq([
        @tactics.mp_tac(check), kildall_asm_rw([]), @tactics.disch_then(eq => {
          let tail = @simp.rewrite_rule(@list.List([eq, thm("asmgen_it1_is_parent")]))(facts[0])
          seq([@tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.concl(tail)))), rw([tail])])
        }),
      ])
      seq([
        rw([find, jump]), @tactics.thenl(seq([@class.cond_cases_tac, rw([])]),
          @list.List([here, @tactics.accept_tac(@drule.match_mp(ih)(facts[0]))])),
      ])
    })),
  ]))
  lemma("asmgen_transl_code_label", label + asmgen_args + (
    #|∀ tc : Asm_code, asmgen_transl_code(reloc, f, il, ep) == OK(tc) →
  ) + result("il", "tc"), seq([
    gen, gen, gen, @tactics.thenl(@lists.list_induct_tac, @list.List([first, later])),
  ]))
  lemma("asmgen_transf_function_tail", asmgen_translated + (
    #|(∃ tc : Asm_code, asmgen_transl_code(reloc, f, mach_fn_code(f), T) == OK(tc) &&
    #|  asmgen_tail_nolabel(tc, asm_fn_code(tf)))
  ), seq([
    gens, @tactics.disch_then(h => @tactics.choose_then(shape => {
      let (tr, eq) = @bool.conj_pair(shape)
      seq([
        @tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.concl(tr)))),
        rw([tr, eq, thm("asm_fn_code")]), asmgen_tail_tac(),
      ])
    })(cminorgen_apply("asmgen_transf_function_inv", [h]))),
  ]))
  lemma("asmgen_transl_find_label", label + asmgen_translated +
    result("mach_fn_code(f)", "asm_fn_code(tf)"), seq([
    gens, @tactics.disch_then(h => @tactics.choose_then(body => {
      let (tr, tail) = @bool.conj_pair(body)
      let skip = @drule.match_mp(@bool.spec(lbl, thm("asmgen_tail_nolabel_find_label")))(tail)
      let found = @drule.match_mp(@bool.spec(lbl, thm("asmgen_transl_code_label")))(tr)
      seq([rw([skip]), @tactics.accept_tac(found)])
    })(cminorgen_apply("asmgen_transf_function_tail", [h]))),
  ]))
}

///|
/// Branching preserves all registers except PC. At the new PC the target
/// suffix agrees with the source continuation and the parent flag is clear.
fn prove_asmgen_goto_label() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let search = @bool.spec(tm("(lbl : Positive)"), thm("asmgen_transl_find_label"))
  let zero = tm("int_of_num(0)")
  let cancel = @int.int_arith(tm("∀ n : Int, n - int_of_num(0) == n"))
  let pos = tm("(pos : Int)")
  let tc = tm("(tc : Asm_code)")
  let rs = tm("emap_set(Asm_PC, Vptr((b : Positive), integers_repr((pos : Int))), (rs : Asm_regset))")
  lemma("asmgen_find_label_goto_label", asmgen_reloc + "∀ ge : Mach_genv, " + asmgen_function + (
    #|∀ tf : Asm_function, ∀ lbl : Positive, ∀ rs : Asm_regset, ∀ m : Mem, ∀ c : Mach_code,
    #|∀ b : Positive, ∀ ofs : Word[64], genv_find_funct_ptr(ge, b) == SOME(Internal(f)) →
    #|asmgen_transf_function(reloc, f) == OK(tf) → rs(Asm_PC) == Vptr(b, ofs) →
    #|mach_find_label(lbl, mach_fn_code(f)) == SOME(c) →
    #| (∃ tc : Asm_code, ∃ rs' : Asm_regset, asm_goto_label(tf, lbl, rs, m) == Asm_Next(rs', m) &&
    #|   asmgen_transl_code_at_pc(reloc, ge, rs'(Asm_PC), b, f, c, F, tf, tc) &&
    #|   (∀ r : Asm_preg, !(r == Asm_PC) → rs'(r) == rs(r)))
  ), seq([
    gens, cminorgen_intros(4, h => {
      let found = @simp.rewrite_rule(@list.List([h[3]]))(@drule.match_mp(search)(h[1]))
      @tactics.x_choose_then(tc)(body => {
        let (label, tr) = @bool.conj_pair(body)
        let at = @bool.spec(zero, cminorgen_apply("asmgen_label_pos_code_tail", [label]))
        @tactics.x_choose_then(pos)(bounds => {
          let fields = @bool.conjuncts_rule(bounds).to_array()
          let tail = @simp.rewrite_rule(@list.List([cancel]))(fields[1])
          let pc = cminorgen_apply("asmgen_code_tail_repr", [h[1], tail])
          seq([
            @tactics.exists_tac(tc), @tactics.exists_tac(rs),
            rw([thm("asm_goto_label"), fields[0], h[2], thm("emap_gss")]),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([@tactics.match_mp_tac(thm("asmgen_transl_code_at_pc_rules")), rw([h[0], h[1], tr, pc])]),
              @tactics.match_accept_tac(thm("emap_gso")),
            ])),
          ])
        })(at)
      })(found)
    }),
  ]))
}

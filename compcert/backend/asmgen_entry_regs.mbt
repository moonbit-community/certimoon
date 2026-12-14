// CompCert v3.18, riscV/Asmgenproof.v. See asmgen.mbt for the license.
// Register effects of builtin calls, external returns and frame allocation.

///|
fn asmgen_alloc_update(sp : String) -> String {
  "asm_nextinstr(emap_set(Asm_IR(Asm_X31), Vundef, emap_set(Asm_IR(Asm_X2), \{sp}, " +
  "emap_set(Asm_IR(Asm_X30), (sp : Val), (rs : Asm_regset)))))"
}

///|
fn prove_asmgen_entry_regs() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let data = thm("asm_data_preg")
  let outside = (r : String) => @tactics.prove(tm("!asm_data_preg(\{r})"), rw([data]))
  let pc = outside("Asm_PC")
  let temp = outside("Asm_IR(Asm_X31)")
  let ra = outside("Asm_IR(Asm_X1)")
  let diff = (h : @kernel.Thm, target : @kernel.Thm) => cminorgen_apply("asmgen_data_diff", [h, target])
  let update = [thm("emap_set"), @ind_types.distinctness("asm_preg"),
    @equal.gsym(@ind_types.distinctness("asm_preg")), @ind_types.distinctness("asm_ireg"),
    @equal.gsym(@ind_types.distinctness("asm_ireg")), @ind_types.injectivity("asm_preg")]
  let pair = (name : String) => @tactics.match_mp_tac(
    @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(thm(name)))
  let regs = asmgen_reg_args
  let values = "∀ v : Val, ∀ v' : Val, " + asmgen_agreement + "val_lessdef(v, v') → "
  let notin = @tactics.prove(tm("∀ rl : List[Mreg], asmgen_preg_notin(Asm_PC, rl)"),
    rw([thm("asmgen_preg_notin_charact"), @equal.gsym(thm("asmgen_preg_of_not_PC"))]))
  let untouched = @bool.spec(tm("destroyed_by_builtin((ef : External_function))"), notin)
  let next = "val_offset_ptr(rs(Asm_PC), integers_one)"
  let target = (
    #|asm_nextinstr(asm_set_res(map_builtin_res(asm_preg_of, res), v',
    #|  asm_undef_regs(MAP(asm_preg_of, destroyed_by_builtin(ef)),
    #|    emap_set(Asm_IR(Asm_X31), Vundef, emap_set(Asm_IR(Asm_X1), Vundef, rs)))))
  )
  lemma("asmgen_builtin_regs", regs + "∀ ef : External_function, ∀ res : Builtin_res[Mreg], " + values + (
    $|asmgen_agree(mach_set_res(res, v, mach_undef_regs(destroyed_by_builtin(ef), ms)), sp, \{target}) &&
    $|\{target}(Asm_PC) == \{next}
  ), seq([
    gens, cminorgen_intros(2, hs => @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([
        @tactics.match_mp_tac(thm("asmgen_agree_nextinstr")), pair("asmgen_agree_set_res"),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            @tactics.match_mp_tac(cminorgen_apply("asmgen_agree_undef_regs", [hs[0]])),
            gens, cminorgen_intros(2, r => rw([
              cminorgen_apply("asmgen_undef_regs_other_2", [r[1]]), thm("emap_set"),
              diff(r[0], temp), diff(r[0], ra),
            ])),
          ]),
          @tactics.accept_tac(hs[1]),
        ])),
      ]),
      rw(update + [thm("asmgen_nextinstr_pc"), cminorgen_apply("asmgen_set_res_other", [pc]),
        cminorgen_apply("asmgen_undef_regs_other_2", [untouched])]),
    ]))),
  ]))
  let returned = (
    #|emap_set(Asm_PC, rs(Asm_IR(Asm_X1)), asm_set_pair(asm_loc_external_result(sg), v',
    #|  asm_undef_caller_save_regs(rs)))
  )
  lemma("asmgen_external_regs", regs + "∀ sg : Signature, " + values + (
    $|asmgen_agree(mach_set_pair(loc_result(sg), v, mach_undef_caller_save_regs(ms)), sp, \{returned}) &&
    $|\{returned}(Asm_PC) == rs(Asm_IR(Asm_X1))
  ), seq([
    gens, cminorgen_intros(2, hs => seq([
      rw([thm("emap_gss"), thm("asm_loc_external_result")]),
      pair("asmgen_agree_set_other"),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        @tactics.match_accept_tac(cminorgen_apply("asmgen_agree_set_pair", [
          cminorgen_apply("asmgen_agree_undef_caller_save_regs", [hs[0]]), hs[1]])),
        @tactics.accept_tac(pc),
      ])),
    ])),
  ]))
  let out = asmgen_alloc_update("sp'")
  lemma("asmgen_allocframe_regs", regs + "∀ sp' : Val, " + asmgen_agreement + (
    #|!(sp' == Vundef) →
    $|asmgen_agree(mach_undef_regs(destroyed_at_function_entry, ms), sp', \{out}) &&
    $|\{out}(Asm_IR(Asm_X30)) == sp && \{out}(Asm_IR(Asm_X1)) == rs(Asm_IR(Asm_X1)) &&
    $|\{out}(Asm_IR(Asm_X2)) == sp'
  ), seq([
    gens, cminorgen_intros(2, hs => @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([
        @tactics.match_mp_tac(thm("asmgen_agree_nextinstr")), pair("asmgen_agree_set_other"),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(kildall_spec_at(thm("asmgen_agree_change_sp"), [
              "mach_undef_regs(destroyed_at_function_entry, (ms : Mach_regset))", "(sp : Val)",
              "emap_set(Asm_IR(Asm_X30), (sp : Val), (rs : Asm_regset))", "(sp' : Val)",
            ]))),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([
                @tactics.match_mp_tac(cminorgen_apply("asmgen_agree_undef_regs", [hs[0]])),
                gens, rw([thm("asmgen_preg_notin"), thm("destroyed_at_function_entry"), thm("asm_preg_of")]),
                @tactics.disch_tac, @tactics.match_accept_tac(thm("emap_gso")),
              ]),
              @tactics.accept_tac(hs[1]),
            ])),
          ]),
          @tactics.accept_tac(temp),
        ])),
      ]),
      rw(update + [thm("asm_nextinstr")]),
    ]))),
  ]))
  lemma("asmgen_prologue_regs", regs + "∀ rs' : Asm_regset, " + asmgen_agreement + (
    #|(∀ r : Asm_preg, !(r == Asm_PC) → !(r == Asm_IR(Asm_X31)) → rs'(r) == rs(r)) →
    #|asmgen_agree(ms, sp, asm_nextinstr(rs')) &&
    #|asm_nextinstr(rs', Asm_IR(Asm_X30)) == rs(Asm_IR(Asm_X30))
  ), seq([
    gens, cminorgen_intros(2, hs => @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([
        @tactics.match_mp_tac(thm("asmgen_agree_nextinstr")),
        @tactics.match_mp_tac(cminorgen_apply("asmgen_agree_exten", [hs[0]])), gens,
        @tactics.disch_then(r => @tactics.accept_tac(rtlgen_apply(hs[1], [diff(r, pc), diff(r, temp)]))),
      ]),
      seq([rw(update + [thm("asm_nextinstr")]), @tactics.match_mp_tac(
        @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(hs[1])), rw(update)]),
    ]))),
  ]))
}

// CompCert v3.18, backend/Asmgenproof0.v, external calls and builtins.
// See asmgen_regs_proof.mbt for the license.

///|
fn prove_asmgen_extcall() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mem = "∀ m : Mem, ∀ m' : Mem, "
  let pre = asmgen_agreement + "mem_extends(m, m') → "
  let args = asmgen_reg_args + mem
  let src = "∀ ms : Mach_regset, ∀ m : Mem, ∀ sp : Val, "
  let dst = "∀ rs : Asm_regset, ∀ m' : Mem, " + pre
  let loc = "∀ l : Loc, ∀ v : Val, "
  let pair = "∀ p : Rpair[Loc], ∀ v : Val, "
  let source = "mach_extcall_arg(ms, m, sp, l, v) → "
  let target = "(∃ v' : Val, asm_extcall_arg(rs, m', l, v') && val_lessdef(v, v'))"
  let (reg, stack) = @bool.conj_pair(thm("asm_extcall_arg_rules"))
  // The Mach stack pointer is exactly the value held in X2. An extending
  // memory can only make the load from this address more defined.
  let load = @simp.rewrite_rule(@list.List([]))(kildall_spec_at(stack, [
    "(rs : Asm_regset)", "(m' : Mem)", "(ofs : Int)", "(ty : Typ)", "fe_ofs_arg + int_of_num(4) * (ofs : Int)",
  ]))
  let one = @tactics.prove(tm(src + loc + source + "(" + dst + target + ")"), seq([
    @tactics.match_mp_tac(thm("mach_extcall_arg_induct")),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      op_meson([reg, thm("asmgen_preg_val")]),
      seq([
        gens, rw([thm("mach_load_stack")]), @tactics.disch_then(before => seq([
          gens, cminorgen_intros(2, h => {
            let addr = @basics.strip_comb(@equal.lhs(@kernel.concl(before))).1.unsafe_nth(2)
            let same = @bool.spec(addr, @bool.conjunct1(thm("val_lessdef_rules")))
            let after = cminorgen_apply("mem_loadv_extends", [h[1], before, same])
            let ptr = cminorgen_apply("asmgen_sp_val", [h[0]])
            op_meson([@equal.subs(@list.List([ptr]), after), load])
          }),
        ])),
      ]),
    ])),
  ]))
  lemma("asmgen_extcall_arg_match", args + loc + pre + source + target, op_meson([one]))
  let source_pair = "mach_extcall_arg_pair(ms, m, sp, p, v) → "
  let target_pair = "(∃ v' : Val, asm_extcall_arg_pair(rs, m', p, v') && val_lessdef(v, v'))"
  let (single, double) = @bool.conj_pair(thm("asm_extcall_arg_pair_rules"))
  let packed = @tactics.prove(tm(src + pair + source_pair + "(" + dst + target_pair + ")"), seq([
    @tactics.match_mp_tac(thm("mach_extcall_arg_pair_induct")),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      op_meson([single, one]),
      seq([
        gens, @tactics.disch_then(parts => seq([
          gens, cminorgen_intros(2, h => {
            let arg = (fact : @kernel.Thm) => cminorgen_apply("asmgen_extcall_arg_match", h + [fact])
            op_meson([arg(@bool.conjunct1(parts)), arg(@bool.conjunct2(parts)), double, thm("longofwords_lessdef")])
          }),
        ])),
      ]),
    ])),
  ]))
  lemma("asmgen_extcall_arg_pair_match", args + pair + pre + source_pair + target_pair, op_meson([packed]))
  let (nil, cons) = @bool.conj_pair(thm("list_forall2_rules"))
  let intro = @bool.ispec(tm("asm_extcall_arg_pair((rs : Asm_regset), (m' : Mem))"), cons)
  lemma("asmgen_extcall_args_match", args + pre + (
    #|(∀ ll : List[Rpair[Loc]], ∀ vl : List[Val], list_forall2(mach_extcall_arg_pair(ms, m, sp), ll, vl) →
    #|  (∃ vl' : List[Val], list_forall2(asm_extcall_arg_pair(rs, m'), ll, vl') && val_lessdef_list(vl, vl')))
  ), seq([
    gens, cminorgen_intros(2, h => seq([
      @tactics.match_mp_tac(thm("list_forall2_induct_at")),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([@tactics.exists_tac(tm("(NIL : List[Val])")), rw([nil, @bool.conjunct1(thm("val_lessdef_list_rules"))])]),
        seq([
          gens, @tactics.disch_then(items => {
            let first = cminorgen_apply("asmgen_extcall_arg_pair_match", h + [@bool.conjunct1(items)])
            let rest = @bool.conjunct2(@bool.conjunct2(items))
            @tactics.x_choose_then(tm("(v' : Val)"))(x =>
              @tactics.x_choose_then(tm("(vl' : List[Val])"))(xs => seq([
                @tactics.exists_tac(tm("CONS((v' : Val), (vl' : List[Val]))")),
                rw([thm("val_lessdef_list_cons"), @bool.conjunct2(x), @bool.conjunct2(xs)]),
                @tactics.match_mp_tac(intro), rw([@bool.conjunct1(x), @bool.conjunct1(xs)]),
              ]))(rest))(first)
          }),
        ]),
      ])),
    ])),
  ]))
  lemma("asmgen_extcall_arguments_match", "∀ ms : Mach_regset, " + mem + (
    #|∀ sp : Val, ∀ rs : Asm_regset, ∀ sg : Signature, ∀ args : List[Val],
    #|asmgen_agree(ms, sp, rs) → mem_extends(m, m') → mach_extcall_arguments(ms, m, sp, sg, args) →
    #|  (∃ args' : List[Val], asm_extcall_arguments(rs, m', sg, args') && val_lessdef_list(args, args'))
  ), seq([
    gens, rw([thm("mach_extcall_arguments"), thm("asm_extcall_arguments")]),
    cminorgen_intros(3, h => @tactics.accept_tac(cminorgen_apply("asmgen_extcall_args_match", h))),
  ]))
}

///|
fn prove_asmgen_builtins() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let ge = "∀ ge : Senv, "
  let ctx = ge + "∀ rs : Asm_regset, ∀ sp : Val, ∀ m : Mem, "
  let arg = "∀ a : Builtin_arg[Mreg], ∀ v : Val, "
  let args = "∀ al : List[Builtin_arg[Mreg]], ∀ vl : List[Val], "
  let read = "(r : Mreg) => rs(asm_preg_of(r))"
  let mapped = "eval_builtin_arg(ge, rs, sp, m, map_builtin_arg(asm_preg_of, a), v)"
  // Generalize the source register file for induction over evaluation.
  // Only BA depends on the register mapping. The compound arguments
  // transport both subevaluations under that same mapping.
  let rules = @bool.conjuncts_rule(thm("eval_builtin_arg_rules")).to_array()
  let rename = @tactics.prove(tm(ge + "∀ e : Mach_regset, ∀ sp : Val, ∀ m : Mem, " + arg + (
    #|eval_builtin_arg(ge, e, sp, m, a, v) →
    $|(∀ rs : Asm_regset, (∀ r : Mreg, e(r) == rs(asm_preg_of(r))) → \{mapped})
  )), seq([
    @tactics.match_mp_tac(thm("eval_builtin_arg_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(rules.map(rule =>
      seq([rw([thm("map_builtin_arg")]), strip, op_meson([rule])])))),
  ]))
  lemma("asmgen_builtin_arg_match", ctx + arg + "eval_builtin_arg(ge, \{read}, sp, m, a, v) → \{mapped}", seq([
    gens, @tactics.disch_then(h => seq([@tactics.match_mp_tac(@drule.match_mp(rename)(h)), rw([])])),
  ]))
  let lists = thm("list_forall2_rules")
  let intro = @bool.ispec(tm("eval_builtin_arg((ge : Senv), (rs : Asm_regset), (sp : Val), (m : Mem))"),
    @bool.conjunct2(lists))
  let many = @tactics.prove(tm(ctx + args + (
    $|eval_builtin_args(ge, \{read}, sp, m, al, vl) →
    #|eval_builtin_args(ge, rs, sp, m, MAP(map_builtin_arg(asm_preg_of), al), vl)
  )), seq([
    @tactics.replicate_tac(4, gen), rw([thm("eval_builtin_args")]),
    @tactics.match_mp_tac(thm("list_forall2_induct_at")),
    rw([@lists.thm("MAP"), @bool.conjunct1(lists)]), gens, @tactics.disch_then(h => {
      let eval = @drule.match_mp(thm("asmgen_builtin_arg_match"))(@bool.conjunct1(h))
      @tactics.accept_tac(@drule.match_mp(intro)(@bool.conj(eval, @bool.conjunct2(@bool.conjunct2(h)))))
    }),
  ]))
  let extends_eval = @simp.rewrite_rule(@list.List([]))(kildall_spec_at(thm("eval_builtin_args_lessdef"), [
    "(ge : Senv)", "(ms : Mach_regset)", "(r : Mreg) => (rs : Asm_regset)(asm_preg_of(r))",
    "(sp : Val)", "(m : Mem)", "(m' : Mem)",
  ]))
  lemma("asmgen_builtin_args_match", ge + asmgen_reg_args + "∀ m : Mem, ∀ m' : Mem, " +
    asmgen_agreement + "mem_extends(m, m') → (" + args + (
      #|eval_builtin_args(ge, ms, sp, m, al, vl) →
      #|  (∃ vl' : List[Val], eval_builtin_args(ge, rs, sp, m', MAP(map_builtin_arg(asm_preg_of), al), vl') &&
      #|    val_lessdef_list(vl, vl')))
    ), seq([
      gens, cminorgen_intros(2, h => {
        let values = cminorgen_apply("asmgen_agree_mregs", [h[0]])
        let eval = rtlgen_apply(extends_eval, [values, h[1]])
        seq([gens, @tactics.disch_then(before =>
          @tactics.choose_then(result => {
            let (converted, relation) = @bool.conj_pair(result)
            seq([
              @tactics.exists_tac(@kernel.rand(@kernel.concl(converted))),
              @tactics.accept_tac(@bool.conj(@drule.match_mp(many)(converted), relation)),
            ])
          })(@drule.match_mp(eval)(before)))])
      }),
    ]))
  let update = [thm("asm_set_res"), thm("map_builtin_res")]
  lemma("asmgen_agree_set_res", "∀ res : Builtin_res[Mreg], " + asmgen_reg_args + (
    #|∀ v : Val, ∀ v' : Val, asmgen_agree(ms, sp, rs) → val_lessdef(v, v') →
    #|  asmgen_agree(mach_set_res(res, v, ms), sp, asm_set_res(map_builtin_res(asm_preg_of, res), v', rs))
  ), seq([
    @tactics.match_mp_tac(thm("builtin_res_induct")), rw(update + [thm("mach_set_res")]), strip,
    op_meson([thm("asmgen_agree_set_mreg_parallel"), thm("hiword_lessdef"), thm("loword_lessdef")]),
  ]))
  let target = "∀ r : Asm_preg, ∀ res : Builtin_res[Mreg], ∀ v : Val, ∀ rs : Asm_regset, "
  let preserved = "asm_set_res(map_builtin_res(asm_preg_of, res), v, rs, r) == rs(r)"
  lemma("asmgen_set_res_other_1", target + "(∀ mr : Mreg, !(r == asm_preg_of(mr))) → " + preserved, seq([
    gen, @tactics.match_mp_tac(thm("builtin_res_induct")), rw(update), op_meson([thm("emap_gso")]),
  ]))
  lemma("asmgen_set_res_other", target + "!asm_data_preg(r) → " + preserved, seq([
    gens, @tactics.disch_tac, @tactics.match_mp_tac(thm("asmgen_set_res_other_1")),
    op_meson([thm("asmgen_preg_of_data")]),
  ]))
}

///|
fn prove_asmgen_regs() -> Unit raise {
  prove_asmgen_pregs()
  prove_asmgen_agree()
  prove_asmgen_undef()
  prove_asmgen_extcall()
  prove_asmgen_builtins()
}

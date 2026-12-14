// CompCert v3.18, riscV/Asmgenproof1.v, transl_op_correct (cmp and sel).
// See asmgen.mbt for the license.

///|
fn prove_asmgen_select() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let undefined = @bool.conjunct2(thm("val_lessdef_rules"))
  let normalize = thm("lessdef_normalize")
  lemma("asmgen_select_same", (
    #|∀ ob : Option[Bool], ∀ x : Val, ∀ ty : Typ,
    #|val_lessdef(val_select(ob, x, x, ty), x)
  ), seq([
    gens, cases_on("ob", "Option[Bool]", "option"), rw([thm("val_select"), undefined, normalize]),
    @class.cond_cases_tac, rw([normalize]),
  ]))
  let values = [
    thm("vtrue"), thm("vfalse"), thm("vone"), thm("vzero"), @ind_types.injectivity("val"),
    @ind_types.distinctness("val"), thm("integers_one_not_zero"), @equal.gsym(thm("integers_one_not_zero")),
  ]
  lemma("asmgen_select_correct", (
    #|∀ ob : Option[Bool], ∀ x : Val, ∀ y : Val, ∀ ty : Typ, ∀ b : Val,
    #|val_lessdef(val_of_optbool(ob), b) →
    #|val_lessdef(val_select(ob, x, y, ty), if b == vone { x } else { if b == vzero { y } else { Vundef } })
  ), seq([
    gens, cases_on("ob", "Option[Bool]", "option"),
    rw([thm("val_select"), thm("val_of_optbool"), undefined]),
    @class.cond_cases_tac,
    @tactics.disch_then(h => {
      let eq = @simp.rewrite_rule(@list.List([thm("val_lessdef_iff")] + values))(h)
      rw([@equal.sym(eq), normalize] + values)
    }),
  ]))
}

///|
/// Comparisons directly return the required result. A select with two
/// different sources first writes the comparison to X31, then runs Pcsel
/// with the original source registers and undefines X31.
fn asmgen_run_cond(
  tr : @kernel.Thm, scratch : Array[@kernel.Thm], compare : Bool,
) -> @tactics.Tactic raise {
  let updates = asmgen_op_updates() + scratch
  let operands = @basics.strip_comb(@equal.lhand(@kernel.concl(tr))).1.to_array()
  let post = thm("asmgen_op_result")
  let correct = thm("asmgen_transl_cond_op_correct")
  let select = thm("asmgen_select_correct")
  g => {
    let args = @basics.strip_comb(g.1).1.to_array()
    let rule = @bool.specl(@list.List([args[0], args[1]] + operands +
      [args[2], args[3], args[4]]), correct)
    // The argument split may have exposed a third list element.
    let result = @simp.rewrite_rule(@list.List([@lists.thm("MAP")]))(@bool.mp(rule, tr))
    if compare {
      seq([rw([post]), @tactics.accept_tac(result)])(g)
    } else {
      asmgen_ireg_choose("mid", result, a => {
        args[2] = operands[3]
        args[3] = @common.tm("(mid : Asm_regset)")
        let (last, out) = asmgen_run_prefix(args, updates)
        let run = cminorgen_apply("asmgen_exec_straight_trans", [a[0], last])
        seq([
          rw([post]), @tactics.exists_tac(out), rw([run] + updates),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([@simp.simp_tac(@list.List([a[2]] + updates)),
              @tactics.match_mp_tac(select), @tactics.accept_tac(a[1])]),
            seq([@tactics.repeat_tac(@tactics.strip_tac), @simp.asm_simp_tac(@list.List([a[2]]))]),
          ])),
        ])
      })(g)
    }
  }
}

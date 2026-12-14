// CompCert v3.18, riscV/Asmgenproof1.v, condition operators.
// See asmgen.mbt for the license.

///|
// The hardware comparison may have reversed polarity. If its answer
// needs inverting, the same xor-immediate as for integer tests suffices.
fn asmgen_float_condition(kind : String, neg : Bool) -> @kernel.Thm raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let cmp = if kind == "float" { "val_cmpf" } else { "val_cmpfs" }
  let name = "asmgen_transl_cond_" + kind
  let pair = "\{name}((cmp : Comparison), (rd : Asm_ireg), (r1 : Asm_freg), (r2 : Asm_freg))"
  let normal = "SND(\{pair})"
  let result = "\{cmp}((cmp : Comparison), (rs : Asm_regset)(Asm_FR((r1 : Asm_freg))), rs(Asm_FR((r2 : Asm_freg))))"
  let v = "(if \{normal} { \{result} } else { val_notbool(\{result}) })"
  let op = kildall_spec_at(thm(name + "_correct"), [
    "(ge : Asm_genv)", "(tf : Asm_function)", "(rs : Asm_regset)", "(m : Mem)",
    "(cmp : Comparison)", "(rd : Asm_ireg)", "(r1 : Asm_freg)", "(r2 : Asm_freg)",
    "FST(\{pair})", normal, v,
  ])
  let eq = @equal.sym(@bool.ispec(tm(pair), @pair.thm("PAIR")))
  let exec = @bool.mp(@bool.mp(op, eq), @kernel.refl(tm(v)))
  let notnot = @tactics.prove(tm((
    #|∀ ob : Option[Bool],
    #|val_xor(val_notbool(val_of_optbool(ob)), Vint(integers_one)) == val_of_optbool(ob)
  )), seq([
    gens, rw([@equal.gsym(thm("notbool_negb_3")), @equal.gsym(thm("asmgen_xor_optbool"))]),
    cases_on("ob", "Option[Bool]", "option"), rw([thm("option_map")]),
  ]))
  let finish = (invert : Bool) => {
    let rule = if invert { "asmgen_exec_ireg_xor" } else { "asmgen_exec_ireg_instr" }
    let post = cminorgen_apply(rule, [exec])
    @tactics.pop_assum(h => {
      let rules = [h, thm(cmp), notnot, @equal.gsym(thm("asmgen_xor_optbool")), thm("notbool_negb_3")]
      seq([rw(rules), @tactics.match_accept_tac(@simp.rewrite_rule(@list.List(rules))(post))])
    })
  }
  let polarity = (if neg { "!" } else { "" }) + normal
  let code = (
    $|CONS(FST(\{pair}), (if \{polarity} { k } else { CONS(Asm_Pxoriw(rd, Asm_X(rd), integers_one), k) }))
  )
  let bool = "\{cmp}_bool(cmp, rs(Asm_FR(r1)), rs(Asm_FR(r2)))"
  let eval = if neg { "option_map((b : Bool) => !b, \{bool})" } else { bool }
  @tactics.prove(tm(asmgen_exec_args + (
    #|∀ cmp : Comparison, ∀ rd : Asm_ireg, ∀ r1 : Asm_freg, ∀ r2 : Asm_freg,
    #|∀ k : Asm_code, ∀ rs : Asm_regset, ∀ m : Mem,
  ) + asmgen_ireg_post(code, "val_of_optbool(\{eval})", false)), seq([
    gens, @tactics.thenl(@tactics.disj_cases_tac(@bool.spec(tm(normal), @class.thm("EXCLUDED_MIDDLE"))), @list.List([finish(neg), finish(!neg)])),
  ]))
}

///|
fn prove_asmgen_cond_op() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let env = asmgen_exec_args
  let outer = env + "∀ c : Asm_code, ∀ rd : Asm_ireg, ∀ v : Val, ∀ k : Asm_code, ∀ rs : Asm_regset, ∀ m : Mem, "
  let weaker = asmgen_cond_ireg_post("c", "v", true)
  let exact = @tactics.prove(tm(outer + asmgen_ireg_post("c", "v", false) + " → " + weaker),
    seq([rw([thm("val_lessdef_cases")]), op_meson([])]))
  let signed = @tactics.prove(tm(outer + asmgen_cond_ireg_post("c", "v", false) + " → " + weaker), op_meson([]))
  let normalize = @simp.rewrite_rule(@list.List([
    thm("asm_get0w"), thm("asm_get0l"), thm("val_cmp"), thm("val_cmpu"),
    thm("val_cmpl"), thm("val_cmplu"), thm("asmgen_val_maketotal_bool"),
  ]))
  let integer = (bits : String, sign : String, imm : Bool) => {
    let suffix = "_int\{bits}\{sign}_correct"
    if imm {
      let rule = thm("asmgen_transl_condimm" + suffix)
      @tactics.first_assum(h => {
        let ne = cminorgen_apply("asmgen_ireg_of_not_X31'", [h])
        @tactics.match_accept_tac(normalize(@drule.match_mp(rule)(ne)))
      })
    } else {
      let rule = kildall_spec_at(thm("asmgen_transl_cond" + suffix), [
        "(ge : Asm_genv)", "(tf : Asm_function)", "(cmp : Comparison)", "(rd : Asm_ireg)",
        "Asm_X((x : Asm_ireg))", "Asm_X((y : Asm_ireg))",
      ])
      seq([@tactics.match_mp_tac(if sign == "s" { signed } else { exact }),
        @tactics.match_accept_tac(@bool.gen_all(normalize(rule)))])
    }
  }
  let name = "asmgen_transl_cond_op"
  let value = "val_of_optbool(eval_condition(cond, MAP(rs, MAP(asm_preg_of, args)), m))"
  lemma(name + "_correct", env + (
    #|∀ cond : Condition, ∀ rd : Asm_ireg, ∀ args : List[Mreg],
    #|∀ k : Asm_code, ∀ c : Asm_code, ∀ rs : Asm_regset, ∀ m : Mem,
    #|asmgen_transl_cond_op(cond, rd, args, k) == OK(c) →
  ) + asmgen_cond_ireg_post("c", value, true), seq([
    gens, asmgen_condition_cases(name, integer, (kind, neg) => seq([
      @tactics.match_mp_tac(exact), @tactics.match_accept_tac(asmgen_float_condition(kind, neg)),
    ])),
  ]))
}

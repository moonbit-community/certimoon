// CompCert v3.18, riscV/Asmgenproof1.v, integer condition operators.
// See asmgen.mbt for the license.

///|
fn asmgen_cond_ireg_post(code : String, value : String, scratch : Bool) -> String {
  asmgen_ireg_outcome(code, "val_lessdef(\{value}, rs'(Asm_IR(rd)))", scratch)
}

///|
// A comparison followed by xor-immediate 1 computes its complement.
// The PC advances once per instruction. Only the destination is changed.
fn prove_asmgen_ireg_xor() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let invert = "Asm_Pxoriw((rd : Asm_ireg), Asm_X(rd), integers_one)"
  let code = "CONS(i, CONS(\{invert}, k))"
  let value = "val_xor((v : Val), Vint(integers_one))"
  let first = "asm_nextinstr(emap_set(Asm_IR((rd : Asm_ireg)), (v : Val), (rs : Asm_regset)))"
  let last = "asm_nextinstr(emap_set(Asm_IR((rd : Asm_ireg)), \{value}, \{first}))"
  let two = kildall_spec_at(thm("asmgen_exec_straight_two"), [
    "(ge : Asm_genv)", "(tf : Asm_function)", "(i : Asm_instruction)", invert, "(k : Asm_code)",
    "(rs : Asm_regset)", "(m : Mem)", first, "(m : Mem)", last, "(m : Mem)",
  ])
  let preg = @ind_types.distinctness("asm_preg")
  let update = [thm("asm_nextinstr"), thm("emap_set"), preg, @equal.gsym(preg)]
  lemma("asmgen_exec_ireg_xor", asmgen_exec_args + (
    #|∀ i : Asm_instruction, ∀ rd : Asm_ireg, ∀ v : Val, ∀ rs : Asm_regset, ∀ m : Mem, ∀ k : Asm_code,
    $|asm_exec_instr(ge, tf, i, rs, m) == Asm_Next(\{first}, m) →
  ) + asmgen_ireg_post(code, value, false), seq([
    gens, @tactics.disch_then(h => seq([
      @tactics.exists_tac(tm(last)), @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([cminorgen_premises(@bool.mp(two, h)), rw(asmgen_exec_instr_rules() + update + [thm("asm_get0w")])]),
        seq([@tactics.repeat_tac(@tactics.strip_tac), kildall_asm_rw(update)]),
      ])),
    ])),
  ]))
  let ob = "∀ ob : Option[Bool], "
  let options = seq([gens, cases_on("ob", "Option[Bool]", "option")])
  let rules = [thm("val_of_optbool"), thm("val_of_bool"), thm("option_map")]
  lemma("asmgen_val_maketotal_bool", ob + (
    #|val_maketotal(option_map(val_of_bool, ob)) == val_of_optbool(ob)
  ), seq([options, rw([thm("val_maketotal")] + rules)]))
  lemma("asmgen_xor_optbool", ob + (
    #|val_of_optbool(option_map((b : Bool) => !b, ob)) == val_xor(val_of_optbool(ob), Vint(integers_one))
  ), seq([
    options, @class.bool_cases_tac(tm("(a : Bool)")),
    rw(rules + [thm("val_xor"), thm("vtrue"), thm("vfalse"), thm("integers_xor_zero_l"), thm("integers_xor_idem")]),
  ]))
}

///|
fn prove_asmgen_cond_int() -> Unit raise {
  prove_asmgen_ireg_xor()
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let env = asmgen_exec_args
  let regs = "∀ rs : Asm_regset, ∀ m : Mem, "
  let rd = "∀ rd : Asm_ireg, "
  let end = "∀ k : Asm_code, " + regs
  let outer = env + "∀ c : Asm_code, " + rd + "∀ v : Val, " + end
  let loose = asmgen_cond_ireg_post("c", "v", false)
  let exact = @tactics.prove(tm(outer + asmgen_ireg_post("c", "v", false) + " → " + loose),
    seq([rw([thm("val_lessdef_cases")]), op_meson([])]))
  let relax = @tactics.prove(tm("∀ w : Val, " + outer + "val_lessdef(v, w) && " +
    asmgen_ireg_post("c", "w", false) + " → " + loose), op_meson([]))
  let rules = [thm("val_cmp"), thm("val_cmpu"), thm("val_cmpl"), thm("val_cmplu"),
    thm("asmgen_val_maketotal_bool"), thm("asmgen_xor_optbool")]
  let execute = rw(asmgen_exec_instr_rules() + rules)
  let single = stage("single", seq([@tactics.match_mp_tac(thm("asmgen_exec_ireg_instr")), execute]))
  let inverted = stage("inverted", seq([@tactics.match_mp_tac(thm("asmgen_exec_ireg_xor")), execute]))
  for (bits, sign, _) in asmgen_int_cmps {
    let (cmp, ptr, get) = asmgen_branch_cmp(bits, sign)
    let name = "asmgen_transl_cond_int" + bits + sign
    let code = "\{name}(cmp, rd, r1, r2, k)"
    let cmp_value = "val_\{cmp}(\{ptr}cmp, \{get}(rs, r1), \{get}(rs, r2))"
    let value = if bits == "32" { cmp_value } else { "val_maketotal(\{cmp_value})" }
    let signed = sign == "s"
    let post = if signed { asmgen_cond_ireg_post(code, value, false) } else { asmgen_ireg_post(code, value, false) }
    let negate = thm("negate_" + cmp + "_bool")
    let negate = if signed { negate } else { @bool.spec(tm("mem_valid_pointer((m : Mem))"), negate) }
    let ge = @simp.rewrite_rule(@list.List([thm("negate_comparison")]))(@bool.spec(tm("Clt"), negate))
    let le = asmgen_branch_swap(cmp, sign, "Cge")
    let gt = asmgen_branch_swap(cmp, sign, "Clt")
    let weaken = if signed { @tactics.match_mp_tac(exact) } else { @tactics.all_tac }
    let equality = (c : String) => {
      if signed {
        let (un, _, _) = asmgen_branch_cmp(bits, "u")
        let operand = (r : String) => "\{get}((rs : Asm_regset), (\{r} : Asm_ireg0))"
        let result = tm((
          $|val_of_optbool(val_\{un}_bool(mem_valid_pointer((m : Mem)), \{c}, \{operand("r1")}, \{operand("r2")}))
        ))
        seq([
          @tactics.match_mp_tac(@bool.spec(result, relax)),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([@tactics.match_mp_tac(thm("of_optbool_lessdef")),
              @tactics.match_accept_tac(asmgen_signed_equality(bits, c))]),
            single,
          ])),
        ])
      } else { single }
    }
    let normal = seq([weaken, single])
    let flip = seq([weaken, inverted])
    lemma(name + "_correct", env + "∀ cmp : Comparison, " + rd +
      "∀ r1 : Asm_ireg0, ∀ r2 : Asm_ireg0, " + end + post, seq([
        gens, @tactics.thenl(seq([
          cases_on("cmp", "Comparison", "comparison"), rw([thm(name), le, gt, ge] + rules),
        ]), @list.List([equality("Ceq"), equality("Cne"), normal, flip, normal, flip])),
      ]))
  }
}

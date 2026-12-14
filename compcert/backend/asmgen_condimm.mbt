// CompCert v3.18, riscV/Asmgenproof1.v, immediate comparisons.
// See asmgen.mbt for the license.

///|
/// Signed equality reduces to testing the XOR against zero. The signed
/// upper bound is the one case where replacing <= n by < n+1 overflows.
fn asmgen_condimm_values(bits : String) -> Array[@kernel.Thm] raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let arith = selectdiv_arith()
  let word = "Word[\{bits}]"
  let n = "∀ n : \{word}, "
  let x = "∀ x : \{word}, "
  let v = "∀ v : Val, "
  let ctor = if bits == "32" { "Vint" } else { "Vlong" }
  let suffix = if bits == "32" { "" } else { "l" }
  let max = "two_power_nat(\{if bits == "32" { "31" } else { "63" }}) - int_of_num(1)"
  let max_repr = "integers_repr(\{max})"
  let guard_ne = "!integers_eq(n, \{max_repr}) → "
  let next = "integers_add(n, integers_one)"
  let range = (variable : String) => @bool.ispec(tm("(\{variable} : \{word})"), thm("integers_signed_range"))
  let repr = @tactics.prove(tm("integers_signed((\{max_repr} : \{word})) == \{max}"),
    seq([@tactics.match_mp_tac(thm("integers_signed_repr")), arith]))
  let one = @tactics.prove(tm("integers_signed((integers_one : \{word})) == int_of_num(1)"),
    seq([@tactics.match_mp_tac(thm("integers_signed_one")), arith]))
  let successor = @tactics.prove(tm(n + guard_ne +
    "integers_signed(\{next}) == integers_signed(n) + int_of_num(1)"), seq([
      gens, rw([thm("integers_eq_signed"), repr, thm("integers_add_signed"), one]),
      @tactics.disch_tac, @tactics.match_mp_tac(thm("integers_signed_repr")),
      @tactics.mp_tac(range("n")), arith,
    ]))
  let comparisons = [thm("integers_cmp"), thm("integers_lt")]
  let bound = @tactics.prove(tm(x + "integers_cmp(Cle, x, \{max_repr})"), seq([
    gens, rw(comparisons + [repr]), @tactics.mp_tac(range("x")), arith,
  ]))
  let increment = @tactics.prove(tm(n + guard_ne + "(" + x +
    "integers_cmp(Cle, x, n) == integers_cmp(Clt, x, \{next}))"), seq([
      gens, @tactics.disch_then(h => rw(comparisons + [@drule.match_mp(successor)(h)])),
      @int.int_arith_tac,
    ]))
  let cmp = (c : String, a : String, b : String) => {
    let test_value = "val_cmp\{suffix}(\{c}, \{a}, \{ctor}(\{b}))"
    if bits == "32" { test_value } else { "val_maketotal(\{test_value})" }
  }
  let eval = [thm("val_cmp" + suffix), thm("val_cmp" + suffix + "_bool"),
    thm("asmgen_val_maketotal_bool")]
  let cases = seq([gens, cases_on("v", "Val", "val")])
  let xor = "val_xor\{suffix}(v, \{ctor}(n))"
  let equality = (c : String) => @tactics.prove(tm(n + v +
    "\{cmp(c, xor, "integers_zero")} == \{cmp(c, "v", "n")}"), seq([
      cases, rw(eval + [thm("val_xor" + suffix), thm("integers_cmp"), thm("integers_xor_is_zero")]),
    ]))
  let maximum = @tactics.prove(tm(v + "val_lessdef(\{cmp("Cle", "v", max_repr)}, Vint(integers_one))"),
    seq([cases, rw(eval + [bound, thm("val_lessdef_iff"), thm("val_of_optbool"), thm("vtrue")])]))
  let increase = @tactics.prove(tm(n + guard_ne + "(" + v +
    "\{cmp("Cle", "v", "n")} == \{cmp("Clt", "v", next)})"), seq([
      gens, @tactics.disch_then(h => seq([cases, rw(eval + [@drule.match_mp(increment)(h)])])),
    ]))
  [equality("Ceq"), equality("Cne"), maximum, increase]
}

///|
fn prove_asmgen_condimm() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let addr = ["(ge : Asm_genv)", "(tf : Asm_function)"]
  let rd = "(rd : Asm_ireg)"
  let r1 = "(r1 : Asm_ireg)"
  let cmp = "(cmp : Comparison)"
  let k = "(k : Asm_code)"
  let rs = "(rs : Asm_regset)"
  let m = "(m : Mem)"
  let mid = "(mid : Asm_regset)"
  let temp = "Asm_X(Asm_X31)"
  let subst_eq = @tactics.first_x_assum(h => rw([cminorgen_apply("integers_same_if_eq", [h])]))
  let lessdef = thm("val_lessdef_iff")
  for (bits, sign, _) in asmgen_int_cmps {
    let signed = sign == "s"
    let word = "Word[\{bits}]"
    let n = "(n : \{word})"
    let ctor = if bits == "32" { "Vint" } else { "Vlong" }
    let (comparison, ptr, get) = asmgen_branch_cmp(bits, sign)
    let op = "asmgen_transl_cond_int" + bits + sign
    let name = "asmgen_transl_condimm_int" + bits + sign
    let cond = (c : String, r : String, s : String, regs : String) =>
      kildall_spec_at(thm(op + "_correct"), addr + [c, rd, r, s, k, regs, m])
    let value = "val_\{comparison}(\{ptr}cmp, rs(Asm_IR(r1)), \{ctor}(n))"
    let value = if bits == "32" { value } else { "val_maketotal(\{value})" }
    let code = "\{name}(cmp, rd, r1, n, k)"
    let arithmetic = if signed { asmgen_condimm_values(bits) } else { [] }
    let compare_result = (proof : @kernel.Thm, rules : Array[@kernel.Thm]) => {
      let result = @simp.rewrite_rule(@list.List([thm(get)] + rules))(proof)
      if signed { @tactics.accept_tac(result) } else { rw([result, lessdef]) }
    }
    let zero = seq([
      subst_eq,
      asmgen_ireg_choose("out", cond(cmp, "Asm_X(\{r1})", "Asm_X0", rs), a =>
        asmgen_ireg_finish(a, compare_result(a[1], []))),
    ])
    lemma(name + "_correct", asmgen_exec_args + (
      #|∀ cmp : Comparison, ∀ rd : Asm_ireg, ∀ r1 : Asm_ireg,
      $|∀ n : \{word}, ∀ k : Asm_code, ∀ rs : Asm_regset, ∀ m : Mem, !(r1 == Asm_X31) →
    ) + asmgen_cond_ireg_post(code, value, true), seq([
      gens, rw([thm(name)]), @tactics.disch_then(ne => {
        let apply_imm = (instruction : String, imm : String, suffix : String) =>
          @bool.mp(kildall_spec_at(thm("asmgen_\{instruction}imm\{bits}_correct"),
            addr + [rd, r1, imm, suffix, rs, m]), ne)
        // In the general case load X31 and then use the ordinary register comparison.
        let fallback = (c : String) => {
          let more = "\{op}(\{c}, \{rd}, Asm_X(\{r1}), \{temp}, \{k})"
          let load = kildall_spec_at(thm("asmgen_loadimm\{bits}_correct"), addr + ["Asm_X31", n, more, rs, m])
          asmgen_ireg_choose("mid", load, a =>
            asmgen_ireg_choose("out", cond(c, "Asm_X(\{r1})", temp, mid), b =>
              asmgen_ireg_join(a, b, compare_result(b[1], [a[1], asmgen_source_preserved(a[2], ne)]))))
        }
        let less = if signed { "slt" } else { "sltu" }
        let lt = asmgen_ireg_choose("out", apply_imm(less, n, k), a =>
          asmgen_ireg_finish(a, rw([a[1], lessdef])))
        let branches = if signed {
          let equality = (c : String, rule : @kernel.Thm) => {
            let more = "\{op}(\{c}, \{rd}, Asm_X(\{rd}), Asm_X0, \{k})"
            asmgen_ireg_choose("mid", apply_imm("xor", n, more), a =>
              asmgen_ireg_choose("out", cond(c, "Asm_X(\{rd})", "Asm_X0", mid), b =>
                asmgen_ireg_join(a, b, compare_result(b[1], [a[1], rule]))))
          }
          let one = kildall_spec_at(thm("asmgen_loadimm32_correct"),
            addr + [rd, "(integers_one : Word[32])", k, rs, m])
          let le = @tactics.thenl(@class.cond_cases_tac, @list.List([
            seq([subst_eq, asmgen_ireg_choose("out", one, a => asmgen_ireg_finish(a, rw([a[1], arithmetic[2]])))]),
            @tactics.first_x_assum(h => {
              let increase = @drule.match_mp(arithmetic[3])(h)
              asmgen_ireg_choose("out", apply_imm("slt", "integers_add(\{n}, integers_one)", k),
                a => asmgen_ireg_finish(a, rw([increase, a[1], lessdef])))
            }),
          ]))
          [equality("Ceq", arithmetic[0]), equality("Cne", arithmetic[1]), lt, le]
        } else {
          [fallback("Ceq"), fallback("Cne"), lt, fallback("Cle")]
        }
        let nonzero = @tactics.thenl(seq([cases_on("cmp", "Comparison", "comparison"), rw([])]),
          @list.List(branches + [fallback("Cgt"), fallback("Cge")]))
        @tactics.thenl(@class.cond_cases_tac, @list.List([zero, nonzero]))
      }),
    ]))
  }
}

// CompCert v3.18, backend/SelectDiv.vp and SelectDivproof.v, divf and
// divfs. See selectdiv.mbt for the license. CompCert's optimization
// uses Float.div_mul_inverse and Float32.div_mul_inverse. Our arithmetic
// is opaque, so the general selectors require a proof of that property
// for every inverse supplied. The default selectors always decline the
// optimization until the floating-point library proves the property.

///|
let selectdiv_floats : Array[(String, String, String, String)] = [
  ("f", "Word[64]", "Ofloatconst", "float"),
  ("fs", "Word[32]", "Osingleconst", "float32"),
]

///|
fn define_selectdiv_float() -> Unit raise {
  let binary = (op : String, b : String) =>
    "CminorSel_Eop(O\{op}, CminorSel_Econs(a, CminorSel_Econs(\{b}, CminorSel_Enil)))"
  for (suffix, word, constant, _) in selectdiv_floats {
    let op = "div" + suffix
    let name = "selectdiv_" + op
    let inverse = "∀ inverse : (\{word}) -> Option[\{word}], "
    let literal = (x : String) => "CminorSel_Eop(\{constant}(\{x}), CminorSel_Enil)"
    def(name + "imm", inverse + (
      $|∀ a : Cminorsel_expr, ∀ n : \{word},
      $|\{name}imm(inverse, a, n) == (match inverse(n) {
      $|  SOME(r) => \{binary("mul" + suffix, literal("r"))};
      $|  NONE => \{binary(op, literal("n"))}
      #|})
    ))
    def(name + "_with_inverse", inverse + (
      #|∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr,
      $|\{name}_with_inverse(inverse, a, b) == (match b {
      $|  \{literal("n")} => \{name}imm(inverse, a, n);
      $|  other => \{binary(op, "b")}
      #|})
    ))
    def(name, "\{name} == \{name}_with_inverse((n : \{word}) => NONE)")
  }
}

///|
fn prove_selectdiv_float() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let eval = selectop_eval_rules()
  let binary = "selectop_binary_constructor_sound"
  let direct = seq([rw(eval), op_meson([])])
  let inputs = seq([@tactics.disch_tac, @tactics.disch_tac, selectop_exact()])
  for (suffix, word, _, fp) in selectdiv_floats {
    let op = "div" + suffix
    let name = "selectdiv_" + op
    let with_inv = name + "_with_inverse"
    let law = "selectdiv_eval_" + op
    let provider = "(\{word}) -> Option[\{word}]"
    let sound = (f : String) => "\{binary}(ge, sp, e, m, \{f}, val_\{op})"
    let result = @common.tm("(inverse : \{provider})((n : \{word}))")
    let split = @tactics.struct_cases_then(eq => seq([
      @tactics.subst1_tac(eq), @tactics.assume_tac(eq),
    ]))(@bool.ispec(result, @ind_types.cases("option")))
    lemma(law + "_with_inverse", selectop_ctx + (
      $|∀ inverse : \{provider},
      $|(∀ n : \{word}, ∀ r : \{word}, inverse(n) == SOME(r) →
      $|  (∀ x : \{word}, \{fp}_div(x, n) == \{fp}_mul(x, r))) →
      $|\{sound(with_inv + "(inverse)")}
    ), seq([
      gens, @tactics.disch_then(valid => {
        let ctor = @common.tm(if suffix == "f" { "Vfloat" } else { "Vsingle" })
        let multiply = @tactics.pop_assum(eq => {
          // The SOME branch evaluates its second argument to the returned literal.
          let (_, some) = @kernel.dest_eq(@kernel.concl(eq))
          let r = @kernel.rand(some)
          seq([
            rw(eval), @tactics.exists_tac(@common.tm("(x : Val)")),
            @tactics.exists_tac(@kernel.mk_comb(ctor, r)),
            @simp.asm_rewrite_tac(@list.List([])),
            cases_on("x", "Val", "val"),
            rw([thm("val_" + op), thm("val_mul" + suffix), @drule.match_mp(valid)(eq)]),
          ])
        })
        let constant = seq([
          rw(eval), @tactics.disch_tac, @tactics.disch_tac, subst_vars(), selectop_exact(),
          rw([thm(name + "imm")]), @tactics.thenl(split, @list.List([direct, multiply])),
        ])
        seq([rw([thm(binary), thm(with_inv)]), gens, selectop_match([constant, seq([inputs, direct])])])
      }),
    ]))
    lemma(law, selectop_ctx + sound(name), seq([
      gens, rw([thm(name)]), @tactics.match_mp_tac(thm(law + "_with_inverse")),
      rw([@ind_types.distinctness("option")]),
    ]))
  }
}

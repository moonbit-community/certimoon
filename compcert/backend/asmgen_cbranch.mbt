// CompCert v3.18, riscV/Asmgenproof1.v, translated conditional branches.
// See asmgen.mbt for the license.

///|
let asmgen_branch_preserved : String =
  "(∀ r : Asm_preg, !(r == Asm_PC) → !(r == Asm_IR(Asm_X31)) → rs'(r) == rs(r))"

///|
fn asmgen_branch_end(code : String, m : String, result : String) -> String {
  (
    #|(∃ rs' : Asm_regset, ∃ i : Asm_instruction,
    $|asmgen_exec_straight_opt(ge, tf, \{code}, rs, \{m}, CONS(i, k), rs', \{m}) &&
    $|asm_exec_instr(ge, tf, i, rs', \{m}) == \{result} &&
    $|\{asmgen_branch_preserved})
  )
}

///|
let asmgen_branch_result : String = "asm_eval_branch(tf, lbl, rs', m, SOME(b))"

///|
// A negated condition reverses the branch polarity, including when the
// original comparison is unordered. Both forms first write X31.
fn asmgen_float_branch(kind : String, negated : Bool) -> @kernel.Thm raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let cmp = if kind == "float" { "val_cmpf" } else { "val_cmpfs" }
  let name = "asmgen_transl_cond_" + kind
  let op = "\{name}((cmp : Comparison), Asm_X31, (r1 : Asm_freg), (r2 : Asm_freg))"
  let normal = (if negated { "!" } else { "" }) + "SND(\{op})"
  let insn = (
    $|(if \{normal} { Asm_Pbnew(Asm_X(Asm_X31), Asm_X0, (lbl : Asm_label)) }
    #| else { Asm_Pbeqw(Asm_X(Asm_X31), Asm_X0, (lbl : Asm_label)) })
  )
  let code = "CONS(FST(\{op}), CONS(\{insn}, k))"
  let bool = "\{cmp}_bool(cmp, rs(Asm_FR(r1)), rs(Asm_FR(r2)))"
  let eval = if negated { "option_map((b : Bool) => !b, \{bool})" } else { bool }
  let value = "val_of_bool(\{normal} == (b : Bool))"
  let rs = tm("asm_nextinstr(emap_set(Asm_IR(Asm_X31), \{value}, (rs : Asm_regset)))")
  let pair = @equal.sym(@bool.ispec(tm(op), @pair.thm("PAIR")))
  let run = cminorgen_apply(name + "_correct", [pair])
  let inv = @tactics.prove(tm((
    #|∀ ob : Option[Bool], ∀ b : Bool, option_map((p : Bool) => !p, ob) == SOME(b) → ob == SOME(!b)
  )), seq([
    gens, cases_on("ob", "Option[Bool]", "option"),
    rw([thm("option_map"), @ind_types.injectivity("option"), @equal.gsym(@ind_types.distinctness("option"))]),
    op_meson([]),
  ]))
  let store = [thm("asm_nextinstr"), thm("emap_set"),
    @ind_types.distinctness("asm_preg"), @equal.gsym(@ind_types.distinctness("asm_preg"))]
  @tactics.prove(tm(asmgen_exec_args + (
    #|∀ cmp : Comparison, ∀ r1 : Asm_freg, ∀ r2 : Asm_freg, ∀ lbl : Asm_label, ∀ k : Asm_code,
    $|∀ rs : Asm_regset, ∀ m : Mem, ∀ b : Bool, \{eval} == SOME(b) →
  ) + asmgen_branch_end(code, "m", asmgen_branch_result)), seq([
    gens, @tactics.disch_then(h => {
      let ev = if negated { @drule.match_mp(inv)(h) } else { h }
      let compare = seq([
        @tactics.match_mp_tac(run), rw([thm(cmp), ev, thm("val_of_optbool")]),
        @class.bool_cases_tac(tm("SND(\{op})")), @class.bool_cases_tac(tm("(b : Bool)")),
        rw([thm("val_of_bool"), thm("vtrue"), thm("vfalse"), thm("val_notbool"),
          thm("integers_eq_true"), @drule.match_mp(thm("integers_eq_false"))(thm("integers_one_not_zero"))]),
      ])
      seq([
        @tactics.exists_tac(rs), @tactics.exists_tac(tm(insn)),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([@tactics.match_mp_tac(thm("asmgen_exec_straight_opt_intro")),
            @tactics.match_mp_tac(@bool.conjunct1(thm("asmgen_exec_straight_rules"))),
            @tactics.thenl(@tactics.conj_tac, @list.List([compare, rw(store)]))]),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([@tactics.match_mp_tac(thm("asmgen_branch_on_X31")), rw(store)]),
            seq([gens, cminorgen_intros(2, hs => rw(store + hs))]),
          ])),
        ])),
      ])
    }),
  ]))
}

///|
// Register comparisons and comparisons with zero need no preparation.
// A nonzero constant is materialized in the reserved X31.
fn asmgen_integer_branch(bits : String, sign : String, imm : Bool) -> @kernel.Thm raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let (cmp, ptr, get) = asmgen_branch_cmp(bits, sign)
  let name = "asmgen_transl_cbranch_int" + bits + sign
  let saved = "!(Asm_IR(x) == Asm_IR(Asm_X31)) → "
  let other = if imm { "∀ n : Word[\{bits}], " } else { "∀ y : Asm_ireg, " }
  let second = if imm {
    if bits == "32" { "Vint(n)" } else { "Vlong(n)" }
  } else { "rs(Asm_IR(y))" }
  let op = (r : String) =>
    "\{name}((cmp : Comparison), Asm_X((x : Asm_ireg)), \{r}, (lbl : Asm_label))"
  let simple = op(if imm { "Asm_X0" } else { "Asm_X((y : Asm_ireg))" })
  let tmp = op("Asm_X(Asm_X31)")
  let code = if imm {
    (
      $|(if integers_eq(n, integers_zero) { CONS(\{simple}, k) }
      $| else { asmgen_loadimm\{bits}(Asm_X31, n, CONS(\{tmp}, k)) })
    )
  } else { "CONS(\{simple}, k)" }
  let goal = asmgen_exec_args + "∀ cmp : Comparison, ∀ x : Asm_ireg, " + other +
    "∀ lbl : Asm_label, ∀ k : Asm_code, ∀ rs : Asm_regset, ∀ m : Mem, ∀ b : Bool, " +
    (if imm { saved } else { "" }) + "val_\{cmp}_bool(\{ptr}cmp, rs(Asm_IR(x)), \{second}) == SOME(b) → " +
    asmgen_branch_end(code, "m", asmgen_branch_result)
  let direct = seq([
    @tactics.disch_then(h => seq([
      @tactics.exists_tac(tm("(rs : Asm_regset)")), @tactics.exists_tac(tm(simple)),
      rw([thm("asmgen_exec_straight_opt_refl")]), @tactics.match_mp_tac(thm(name + "_correct")),
      rw([thm(get), h]),
    ])),
  ])
  if !imm {
    @tactics.prove(tm(goal), seq([gens, direct]))
  } else {
    let load = @bool.specl(@list.List([
      tm("(ge : Asm_genv)"), tm("(tf : Asm_function)"), tm("Asm_X31"),
      tm("(n : Word[\{bits}])"), tm("CONS(\{tmp}, (k : Asm_code))"),
      tm("(rs : Asm_regset)"), tm("(m : Mem)"),
    ]), thm("asmgen_loadimm" + bits + "_correct"))
    let pc = @tactics.prove(tm("!(Asm_IR((x : Asm_ireg)) == Asm_PC)"),
      rw([@ind_types.distinctness("asm_preg"), @equal.gsym(@ind_types.distinctness("asm_preg"))]))
    let constants = [thm("integers_eq"), thm("integers_unsigned"),
      @int.thm("INT_OF_NUM_EQ"), @words.thm("VAL_EQ")]
    @tactics.prove(tm(goal), seq([
      gens, @tactics.disch_then(diff => {
        let setup = @tactics.disch_then(ev => @tactics.choose_then(result => {
          let (prefix, regs) = @bool.conj_pair(result)
          let (value, keep) = @bool.conj_pair(regs)
          let keep = if bits == "64" {
            let once = @tactics.prove(tm((
              #|∀ rs : Asm_regset, ∀ rs' : Asm_regset,
              #|(∀ r : Asm_preg, !(r == Asm_PC) → !(r == Asm_IR(Asm_X31)) →
              $|  !(r == Asm_IR(Asm_X31)) → rs'(r) == rs(r)) → \{asmgen_branch_preserved}
            )), op_meson([]))
            @drule.match_mp(once)(keep)
          } else { keep }
          let same = @bool.mp(@bool.mp(@bool.spec(tm("Asm_IR((x : Asm_ireg))"), keep), pc), diff)
          let rs = @kernel.rator(@equal.lhand(@kernel.concl(value)))
          seq([
            @tactics.exists_tac(rs), @tactics.exists_tac(tm(tmp)),
            rw([cminorgen_apply("asmgen_exec_straight_opt_intro", [prefix])]),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([@tactics.match_mp_tac(thm(name + "_correct")), rw([thm(get), value, same, ev])]),
              @tactics.accept_tac(keep),
            ])),
          ])
        })(load))
        seq([
          rw(constants), @tactics.thenl(@class.cond_cases_tac, @list.List([
            seq([subst_vars(), direct]), setup,
          ])),
        ])
      }),
    ]))
  }
}

///|
// Both branch and value translations inspect the same argument shapes
// and project the same Mach registers in each case.
fn asmgen_condition_cases(
  name : String,
  integer : (String, String, Bool) -> @tactics.Tactic raise,
  floating : (String, Bool) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  let shapes = asmgen_arg_shapes()
  let code = rw([thm(name), @ind_types.distinctness("res")])
  let inject = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))
  let invert = (arity : Int, cls : String, solve : @tactics.Tactic) => seq([
    shapes, code,
    @tactics.disch_then(h => cminorgen_binds(arity, h, (regs, ok) => {
      let preg = regs.map(r => cminorgen_apply("asmgen_" + cls + "reg_of_eq", [r]))
      seq([
        @tactics.subst1_tac(@equal.sym(inject(ok))),
        rw(preg + [@lists.thm("MAP"), thm("eval_condition")]),
        solve,
      ])
    })),
  ])
  let cases = []
  for bits in ["32", "64"] {
    for imm in [false, true] {
      for sign in ["s", "u"] {
        cases.push(invert(if imm { 1 } else { 2 }, "i", integer(bits, sign, imm)))
      }
    }
  }
  for kind in ["float", "single"] {
    for neg in [false, true] {
      cases.push(invert(2, "f", floating(kind, neg)))
    }
  }
  @tactics.thenl(cases_on("cond", "Condition", "condition"), @list.List(cases))
}

///|
fn prove_asmgen_cbranch() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let name = "asmgen_transl_cbranch"
  let args = asmgen_exec_args + (
    #|∀ cond : Condition, ∀ args : List[Mreg], ∀ lbl : Asm_label, ∀ k : Asm_code,
    #|∀ c : Asm_code, ∀ m : Mem,
  )
  let translated = "\{name}(cond, args, lbl, k) == OK(c) → "
  let core = @tactics.prove(tm(args + "∀ rs : Asm_regset, ∀ b : Bool, " + translated +
    "eval_condition(cond, MAP(rs, MAP(asm_preg_of, args)), m) == SOME(b) → " +
    asmgen_branch_end("c", "m", asmgen_branch_result)), seq([
      gens, asmgen_condition_cases(name, (bits, sign, imm) => {
        let theorem = asmgen_integer_branch(bits, sign, imm)
        if imm {
          @tactics.first_assum(h => @tactics.match_accept_tac(
            @drule.match_mp(theorem)(cminorgen_apply("asmgen_ireg_of_not_X31", [h]))))
        } else { @tactics.match_accept_tac(theorem) }
      }, (kind, neg) => @tactics.match_accept_tac(asmgen_float_branch(kind, neg))),
    ]))
  let premises = (b : String) => args + "∀ ms : Mach_regset, " +
    (if b == "b" { "∀ b : Bool, " } else { "" }) + "∀ sp : Val, ∀ rs : Asm_regset, ∀ m' : Mem, " +
    translated + "eval_condition(cond, MAP(ms, args), m) == SOME(\{b}) → " +
    "asmgen_agree(ms, sp, rs) → mem_extends(m, m') → "
  let correct = name + "_correct_1"
  lemma(correct, premises("b") + asmgen_branch_end("c", "m'", "asm_eval_branch(tf, lbl, rs', m', SOME(b))"),
    seq([gens, cminorgen_intros(4, hs => {
      let values = @bool.spec(tm("(args : List[Mreg])"), cminorgen_apply("asmgen_preg_vals", [hs[2]]))
      let eval = cminorgen_apply("eval_condition_lessdef", [values, hs[3], hs[1]])
      @tactics.match_accept_tac(rtlgen_apply(core, [hs[0], eval]))
    })]))
  let simplify = (hs : Array[@kernel.Thm]) => @simp.rewrite_rule(@list.List([thm("asm_eval_branch")]))(
    rtlgen_apply(kildall_spec_at(thm(correct), ["(ge : Asm_genv)", "(tf : Asm_function)"]), hs))
  lemma(name + "_correct_true", premises("T") +
    asmgen_branch_end("c", "m'", "asm_goto_label(tf, lbl, rs', m')"),
    seq([gens, cminorgen_intros(4, hs => @tactics.accept_tac(simplify(hs)))]))
  lemma(name + "_correct_false", premises("F") + (
    #|(∃ rs' : Asm_regset, asmgen_exec_straight(ge, tf, c, rs, m', k, rs', m') &&
    $| \{asmgen_branch_preserved})
  ), seq([
    gens, cminorgen_intros(4, hs => @tactics.choose_then(@tactics.choose_then(h => {
      let (opt, rest) = @bool.conj_pair(h)
      let (branch, keep) = @bool.conj_pair(rest)
      let next = @equal.lhand(@kernel.rand(@kernel.concl(branch)))
      seq([
        @tactics.exists_tac(next),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            @tactics.match_mp_tac(cminorgen_apply("asmgen_exec_straight_opt_right", [opt])),
            @tactics.match_mp_tac(@bool.conjunct1(thm("asmgen_exec_straight_rules"))),
            rw([branch, thm("asmgen_nextinstr_pc")]),
          ]),
          seq([gens, cminorgen_intros(2, facts => rw([
            @drule.match_mp(thm("asmgen_nextinstr_inv"))(facts[0]), rtlgen_apply(keep, facts),
          ]))]),
        ])),
      ])
    }))(simplify(hs))),
  ]))
}

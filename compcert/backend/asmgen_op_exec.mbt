// CompCert v3.18, riscV/Asmgenproof1.v, transl_op_correct.
// See asmgen.mbt for the license. The opcode table used by the generator
// determines the argument shapes and the sequence of register checks.
// A successful check identifies the physical register and, for integer
// operands, rules out the scratch register X31.

///|
fn asmgen_prove_op_case(
  op : String, classes : Array[String], shape : @tactics.Tactic,
) -> @tactics.Tactic raise {
  let fail = @ind_types.distinctness("res")
  let preg = (r : String) => @tactics.struct_cases_tac(
    @bool.spec(@common.tm("asm_preg_of((\{r} : Mreg))"), @ind_types.cases("asm_preg")))
  let moves = seq([preg("res"), preg("x")])
  let simplify = [thm("assertion_failed"), fail, @ind_types.injectivity("res")]
  let eval = [thm("eval_operation"), thm("eval_operation_with_symbols"), @lists.thm("MAP")]
  let opt = @ind_types.injectivity("option")
  let float_zero = [
    thm("val_floatofint"), thm("val_singleofint"), thm("float_of_int_zero"), thm("float32_of_int_zero"),
  ]
  stage(op, seq([
    if op == "Ocmp(cmp)" { @tactics.all_tac } else { shape },
    rw([thm("asmgen_op_error"), fail, @lists.thm("MAP")]),
    if op == "Omove" { moves } else { @tactics.all_tac },
    @tactics.disch_then(h => cminorgen_binds(classes.length(), h, (facts, last) => {
      let regs = classes.mapi((i, cls) => cminorgen_apply("asmgen_" + cls + "_of_eq", [facts[i]]))
      let scratch = []
      for i, cls in classes {
        if cls == "ireg" {
          let safe = cminorgen_apply("asmgen_ireg_of_not_X31'", [facts[i]])
          scratch.push(safe)
          scratch.push(@equal.gsym(safe))
        }
      }
      let execute = (tr : @kernel.Thm) => @tactics.disch_then(ev => {
        let value = @simp.rewrite_rule(@list.List([opt]))(ev)
        let partial = @kernel.is_var(@equal.rhs(@kernel.concl(value))) == false
        let casts = match op {
          "Ocast8signed" | "Ocast16signed" | "Ocast32unsigned" => [thm("asmgen_" + op[1:].to_owned())]
          _ => []
        }
        let extra = scratch + casts + (if partial { [ev] } else { [] }) +
          (if op == "Ofloatconst(d)" || op == "Osingleconst(s)" { float_zero } else { [] })
        seq([
          if partial { @tactics.all_tac } else { rw([@equal.sym(value)]) },
          if op == "Oshrximm(n)" || op == "Oshrxlimm(n)" {
            let name = if op == "Oshrximm(n)" { "asmgen_shrx_shr_2" } else { "asmgen_shrxl_shrl_2" }
            seq([@tactics.mp_tac(cminorgen_apply(name, [ev])), kildall_asm_rw([]),
              @tactics.disch_then(eq => rw([eq]))])
          } else { @tactics.all_tac },
          stage("execute", g => {
            let code = @basics.strip_comb(g.1).1.unsafe_nth(2)
            if tailcall_head("asmgen_transl_cond_op", @equal.lhand(@kernel.concl(tr))) {
              asmgen_run_cond(tr, scratch, op == "Ocmp(cmp)")(g)
            } else if !tailcall_head("CONS", code) || tailcall_head("asmgen_addptrofs", @kernel.rand(code)) {
              asmgen_run_immediate(scratch)(g)
            } else {
              asmgen_run_op(if op == "Osel(cmp, ty)" { [thm("asmgen_select_same")] } else { extra })(g)
            }
          }),
        ])
      })
      seq([
        @tactics.mp_tac(last), @tactics.try_tac(@class.cond_cases_tac), rw(simplify),
        @tactics.disch_then(tr => seq([kildall_asm_rw([@equal.sym(tr)] + regs + eval), execute(tr)])),
      ])
    })),
  ]))
}

///|
fn prove_asmgen_op_exec() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let shape = asmgen_arg_shapes()
  let premise = asmgen_exec_args + asmgen_reloc + (
    #|∀ op : Operation, ∀ args : List[Mreg], ∀ res : Mreg, ∀ k : Asm_code,
    #|∀ rs : Asm_regset, ∀ m : Mem, ∀ v : Val, ∀ c : Asm_code,
    #|asmgen_transl_op(reloc, op, args, res, k) == OK(c) →
    #|eval_operation(ge, rs(Asm_IR(Asm_X2)), op, MAP(rs, MAP(asm_preg_of, args)), m) == SOME(v) →
  )
  lemma("asmgen_transl_op_result", premise +
    "asmgen_op_result(ge, tf, c, rs, m, k, asm_preg_of(res), v)", seq([
    gens, @tactics.thenl(seq([
      cases_on("op", "Operation", "operation"), rw([thm("asmgen_transl_op")]),
    ]), @list.List(asmgen_op_cases().map(row => asmgen_prove_op_case(row.0, row.1, shape)))),
  ]))
  // We have preserved every other register except PC and X31. Neither
  // is a data register, so the Mach clobber list needs no case split.
  let excluded = ["Asm_PC", "Asm_IR(Asm_X31)"].map(r =>
    @tactics.prove(@common.tm("!asm_data_preg(\{r})"), rw([thm("asm_data_preg")])))
  lemma("asmgen_transl_op_correct", premise + (
    #|(∃ rs' : Asm_regset, asmgen_exec_straight(ge, tf, c, rs, m, k, rs', m) &&
    #|  val_lessdef(v, rs'(asm_preg_of(res))) &&
    #|  (∀ r : Asm_preg, asm_data_preg(r) → !(r == asm_preg_of(res)) →
    #|     asmgen_preg_notin(r, destroyed_by_op(op)) → rs'(r) == rs(r)))
  ), seq([
    gens, @tactics.disch_then(tr => @tactics.disch_then(ev => {
      let run = @bool.spec(@common.tm("(tf : Asm_function)"), cminorgen_apply("asmgen_transl_op_result", [tr, ev]))
      let result = @simp.rewrite_rule(@list.List([thm("asmgen_op_result")]))(run)
      asmgen_ireg_choose("out", result, a => seq([
        @tactics.exists_tac(@common.tm("(out : Asm_regset)")), rw([a[0], a[1]]),
        gens, @tactics.disch_then(data => @tactics.disch_then(ne => {
          let safe = excluded.map(h => cminorgen_apply("asmgen_data_diff", [data, h]))
          let keep = @bool.spec(@common.tm("(r : Asm_preg)"), a[2])
          rw([rtlgen_apply(keep, [safe[0], ne, safe[1]])])
        })),
      ]))
    })),
  ]))
}

// CompCert's riscV/Asmgenproof1.v (v3.18), by Xavier Leroy, INRIA, and Prashanth
// Mundkur, SRI International. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. Mundkur's contributions are reused and
// adapted under a Contributor License Agreement between SRI and INRIA.

///|
/// Result of an integer-register constructor. Only instructions using
/// a temporary or loading a literal may clobber X31.
fn asmgen_ireg_post(code : String, value : String, scratch : Bool) -> String {
  asmgen_ireg_outcome(code, "rs'(Asm_IR(rd)) == \{value}", scratch)
}

///|
fn asmgen_ireg_outcome(code : String, predicate : String, scratch : Bool) -> String {
  let extra = if scratch { "!(r == Asm_IR(Asm_X31)) → " } else { "" }
  (
    $|(∃ rs' : Asm_regset, asmgen_exec_straight(ge, tf, \{code}, rs, m, k, rs', m) &&
    $|  \{predicate} &&
    $|  (∀ r : Asm_preg, !(r == Asm_PC) → !(r == Asm_IR(rd)) → \{extra}rs'(r) == rs(r)))
  )
}

///|
fn asmgen_immed_cases(bits : String, name : String) -> @tactics.Tactic raise {
  let n = "(n : Word[\{bits}])"
  seq([
    kildall_split("asmgen_make_immed\{bits}(\{n})", "asmgen_immed" + bits),
    @tactics.mp_tac(@bool.spec(@common.tm(n), thm("asmgen_make_immed\{bits}_sound"))),
    kildall_asm_rw([thm(name + bits)]),
    @tactics.disch_then(h => rw([h])),
  ])
}

///|
/// After loading a literal into X31, a distinct source still holds its
/// initial value. The RV64 load permits X31 as an extra clobber.
fn asmgen_source_preserved(other : @kernel.Thm, ne : @kernel.Thm) -> @kernel.Thm raise {
  @simp.rewrite_rule(@list.List([@ind_types.distinctness("asm_preg"),
    @ind_types.injectivity("asm_preg"), ne]))(
      @bool.spec(@common.tm("Asm_IR((r1 : Asm_ireg))"), other))
}

///|
/// Compose two code prefixes and retain the final instruction's result.
fn asmgen_ireg_join(
  a : Array[@kernel.Thm],
  b : Array[@kernel.Thm],
  value : @tactics.Tactic,
) -> @tactics.Tactic raise {
  let run = cminorgen_apply("asmgen_exec_straight_trans", [a[0], b[0]])
  let dest = @basics.strip_comb(@kernel.concl(b[0])).1.unsafe_nth(6)
  seq([
    @tactics.exists_tac(dest),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      @tactics.accept_tac(run),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        value, seq([@tactics.repeat_tac(@tactics.strip_tac), @simp.asm_simp_tac(@list.List([b[2], a[2]]))]),
      ])),
    ])),
  ])
}

///|
fn asmgen_ireg_choose(
  name : String,
  fact : @kernel.Thm,
  finish : (Array[@kernel.Thm]) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  @tactics.x_choose_then(@common.tm("(\{name} : Asm_regset)"))(h => finish(@bool.conjuncts_rule(h).to_array()))(fact)
}

///|
fn asmgen_imm_semantic(op : String, bits : String, a : String, b : String) -> String {
  let suffix = if bits == "32" { "" } else { "l" }
  if op == "slt" || op == "sltu" {
    let unsigned = if op == "sltu" { "u(mem_valid_pointer(m), " } else { "(" }
    let cmp = "val_cmp\{suffix}\{unsigned}Clt, \{a}, \{b})"
    if bits == "32" { cmp } else { "val_maketotal(\{cmp})" }
  } else {
    "val_\{op}\{suffix}(\{a}, \{b})"
  }
}

///|
fn asmgen_ireg_finish(
  a : Array[@kernel.Thm],
  value : @tactics.Tactic,
) -> @tactics.Tactic raise {
  let dest = @basics.strip_comb(@kernel.concl(a[0])).1.unsafe_nth(6)
  seq([
    @tactics.exists_tac(dest),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      @tactics.accept_tac(a[0]),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        value, seq([@tactics.repeat_tac(@tactics.strip_tac), @simp.asm_simp_tac(@list.List([a[2]]))]),
      ])),
    ])),
  ])
}

///|
fn prove_asmgen_immediate_exec() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let tm = @common.tm
  let env = asmgen_exec_args
  let regs = "∀ rs : Asm_regset, ∀ m : Mem, "
  let rd = "∀ rd : Asm_ireg, "
  let k = "∀ k : Asm_code, "
  let post = asmgen_ireg_post
  let preg = @ind_types.distinctness("asm_preg")
  let update = [thm("asm_nextinstr"), thm("emap_set"), preg, @equal.gsym(preg)]
  let execute = asmgen_exec_instr_rules()
  let single = @tactics.match_mp_tac(@bool.conjunct1(thm("asmgen_exec_straight_rules")))
  let result = seq([
    @tactics.repeat_tac(@tactics.strip_tac), kildall_asm_rw(update),
  ])
  let next = (v : String, rs : String) =>
    "asm_nextinstr(emap_set(Asm_IR((rd : Asm_ireg)), \{v}, \{rs}))"
  lemma("asmgen_exec_ireg_instr", env + "∀ i : Asm_instruction, " + rd + "∀ v : Val, " + regs + k + (
    #|asm_exec_instr(ge, tf, i, rs, m) == Asm_Next(asm_nextinstr(emap_set(Asm_IR(rd), v, rs)), m) →
  ) + post("CONS(i, k)", "v", false), seq([
    gens, @tactics.disch_tac, @tactics.exists_tac(tm(next("(v : Val)", "(rs : Asm_regset)"))),
    @tactics.thenl(@tactics.conj_tac, @list.List([seq([single, kildall_asm_rw(update)]), result])),
  ]))
  // Ploadli invalidates X31 before writing rd, which may itself be X31.
  lemma("asmgen_loadli_correct", env + rd + "∀ n : Word[64], " + k + regs +
    post("CONS(Asm_Ploadli(rd, n), k)", "Vlong(n)", true), seq([
      gens, @tactics.exists_tac(tm(next("Vlong((n : Word[64]))",
        "emap_set(Asm_IR(Asm_X31), Vundef, (rs : Asm_regset))"))),
      @tactics.thenl(@tactics.conj_tac, @list.List([seq([single, rw(execute + update)]), result])),
    ]))
  let weaken = @tactics.prove(tm(env + "∀ c : Asm_code, " + rd + "∀ v : Val, " + k + regs +
    post("c", "v", false) + " → " + post("c", "v", true)), op_meson([]))
  for (bits, suffix, ctor, add) in [("32", "w", "Vint", "val_add"), ("64", "l", "Vlong", "val_addl")] {
    let word = "Word[\{bits}]"
    let hi = "(hi : \{word})"
    let lo = "(lo : \{word})"
    let shift = "integers_shl(\{hi}, integers_repr(int_of_num(12)))"
    let upper = if bits == "32" { shift } else { "integers_sign_ext(int_of_num(32), \{shift})" }
    let sum = "\{ctor}(integers_add(\{upper}, \{lo}))"
    let first = next("\{ctor}(\{upper})", "(rs : Asm_regset)")
    let last = next(sum, first)
    let two = kildall_spec_at(thm("asmgen_exec_straight_two"), [
      "(ge : Asm_genv)", "(tf : Asm_function)", "Asm_Plui\{suffix}((rd : Asm_ireg), \{hi})",
      "Asm_Paddi\{suffix}((rd : Asm_ireg), Asm_X(rd), \{lo})", "(k : Asm_code)",
      "(rs : Asm_regset)", "(m : Mem)", first, "(m : Mem)", last, "(m : Mem)",
    ])
    let eval = execute + [thm("asm_get0" + suffix), thm(add), thm("integers_add_zero_l")]
    let one = seq([@tactics.match_mp_tac(thm("asmgen_exec_ireg_instr")), rw(eval)])
    let hilo = "asmgen_load_hilo\{bits}_correct"
    lemma(hilo, env + rd + "∀ hi : \{word}, ∀ lo : \{word}, " + k + regs +
      post("asmgen_load_hilo\{bits}(rd, hi, lo, k)", sum, false), seq([
        gens, rw([thm("asmgen_load_hilo" + bits)]),
        @tactics.thenl(@class.cond_cases_tac, @list.List([
          seq([
            @tactics.first_x_assum(h => rw([cminorgen_apply("integers_same_if_eq", [h]), thm("integers_add_zero")])),
            one,
          ]),
          seq([
            @tactics.exists_tac(tm(last)),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([cminorgen_premises(two), rw(eval + update)]), result,
            ])),
          ]),
        ])),
      ]))
    let small = if bits == "32" { @tactics.all_tac } else { @tactics.match_mp_tac(weaken) }
    let loads = [seq([small, one]), seq([small, @tactics.match_accept_tac(thm(hilo))])]
    if bits == "64" {
      loads.push(@tactics.match_accept_tac(thm("asmgen_loadli_correct")))
    }
    lemma("asmgen_loadimm\{bits}_correct", env + rd + "∀ n : \{word}, " + k + regs +
      post("asmgen_loadimm\{bits}(rd, n, k)", "\{ctor}(n)", bits == "64"), seq([
        gens, @tactics.thenl(asmgen_immed_cases(bits, "asmgen_loadimm"), @list.List(loads)),
      ]))
  }
  let addr = ["(ge : Asm_genv)", "(tf : Asm_function)"]
  let src = "∀ r1 : Asm_ireg, "
  let arg = ["(rd : Asm_ireg)", "(r1 : Asm_ireg)"]
  let tail = ["(k : Asm_code)", "(rs : Asm_regset)"]
  let mem = "(m : Mem)"
  let temp = "Asm_X(Asm_X31)"
  let neq = "!(r1 == Asm_X31) → "
  for (bits, suffix, ctor) in [("32", "w", "Vint"), ("64", "l", "Vlong")] {
    let word = "Word[\{bits}]"
    let n = "(n : \{word})"
    let args = rd + src + "∀ n : \{word}, " + k + "∀ rs : Asm_regset, "
    let op_ty = "(Asm_ireg, Asm_ireg0, Asm_ireg0) -> Asm_instruction"
    let opi_ty = "(Asm_ireg, Asm_ireg0, \{word}) -> Asm_instruction"
    let ops = "∀ op : \{op_ty}, ∀ opi : \{opi_ty}, "
    let code = "asmgen_opimm\{bits}(op, opi, rd, r1, n, k)"
    let more = "CONS((op : \{op_ty})((rd : Asm_ireg), Asm_X((r1 : Asm_ireg)), \{temp}), (k : Asm_code))"
    // Both the high/low pair and the large literal expand to a load into
    // X31 followed by the register form. Keep their shared suffix explicit.
    let forms = @tactics.prove(tm(ops + rd + src + "∀ n : \{word}, " + k + (
      $|\{code} == CONS(opi(rd, Asm_X(r1), n), k) ||
      $|\{code} == asmgen_loadimm\{bits}(Asm_X31, n, \{more})
    )), seq([
      gens, kildall_split("asmgen_make_immed\{bits}(\{n})", "asmgen_immed" + bits),
      @tactics.mp_tac(@bool.spec(tm(n), thm("asmgen_make_immed\{bits}_sound"))),
      kildall_asm_rw([thm("asmgen_opimm" + bits), thm("asmgen_loadimm" + bits)]),
      @tactics.disch_then(h => rw([h])),
    ]))
    let get = "asm_get0" + suffix
    let name = "asmgen_opimm\{bits}_correct"
    let split = kildall_spec_at(forms, ["(op : \{op_ty})", "(opi : \{opi_ty})"] + arg + [n, tail[0]])
    let load = kildall_spec_at(thm("asmgen_loadimm\{bits}_correct"), addr + ["Asm_X31", n, more, tail[1], mem])
    lemma(name, env + ops + "∀ sem : (Val, Val) -> Val, ∀ m : Mem, " + (
      #|(∀ d : Asm_ireg, ∀ s1 : Asm_ireg0, ∀ s2 : Asm_ireg0, ∀ rs : Asm_regset,
      #|  asm_exec_instr(ge, tf, op(d, s1, s2), rs, m) ==
      $|  Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), sem(\{get}(rs, s1), \{get}(rs, s2)), rs)), m)) →
      $|(∀ d : Asm_ireg, ∀ s : Asm_ireg0, ∀ i : \{word}, ∀ rs : Asm_regset,
      #|  asm_exec_instr(ge, tf, opi(d, s, i), rs, m) ==
      $|  Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), sem(\{get}(rs, s), \{ctor}(i)), rs)), m)) →
    ) + "(" + args + neq + post(code, "sem(rs(Asm_IR(r1)), \{ctor}(n))", true) + ")", seq([
      gens, cminorgen_intros(2, semantics => seq([
        gens, @tactics.disch_then(ne => @tactics.thenl(@tactics.disj_cases_then(h => rw([h]))(split), @list.List([
          seq([
            @tactics.match_mp_tac(weaken), @tactics.match_mp_tac(thm("asmgen_exec_ireg_instr")),
            rw([semantics[1], thm(get)]),
          ]),
          asmgen_ireg_choose("mid", load, a => {
            let run = kildall_spec_at(semantics[0], [
              arg[0], "Asm_X((r1 : Asm_ireg))", temp, "(mid : Asm_regset)",
            ])
            let step = @simp.rewrite_rule(@list.List([thm(get), asmgen_source_preserved(a[2], ne), a[1]]))(run)
            let suffix_run = @bool.spec(tm(tail[0]), cminorgen_apply("asmgen_exec_ireg_instr", [step]))
            asmgen_ireg_choose("out", suffix_run, b => asmgen_ireg_join(a, b, @tactics.accept_tac(b[1])))
          }),
        ]))),
      ])),
    ]))
    // Instantiate both execution premises once for each arithmetic constructor.
    let discharge = (h : @kernel.Thm) => @bool.mp(h, @tactics.prove(@basics.dest_imp(@kernel.concl(h)).0, rw(execute)))
    for (reg, imm) in asmgen_imm_ops {
      let sem = (x : String, y : String) => asmgen_imm_semantic(reg, bits, x, y)
      let instance = kildall_spec_at(thm(name), addr + [
        "Asm_P\{reg}\{suffix}", "Asm_P\{imm}\{suffix}",
        "(a : Val) => (b : Val) => \{sem("a", "b")}", mem,
      ])
      let rule = @simp.rewrite_rule(@list.List([]))(discharge(discharge(instance)))
      let op = "asmgen_\{reg}imm\{bits}"
      lemma(op + "_correct", env + args + "∀ m : Mem, " + neq +
        post("\{op}(rd, r1, n, k)", sem("rs(Asm_IR(r1))", "\{ctor}(n)"), true),
        seq([gens, rw([thm(op)]), @tactics.match_accept_tac(rule)]))
    }
  }
  let params = env + rd + src + "∀ n : Word[64], " + k + regs
  let args = addr + arg + ["(n : Word[64])"] + tail + [mem]
  let code = "asmgen_addptrofs(rd, r1, n, k)"
  let copy_reg = @tactics.prove(tm(env + rd + src + k + regs +
    post("CONS(Asm_Pmv(rd, r1), k)", "rs(Asm_IR(r1))", false)),
    seq([gens, @tactics.match_mp_tac(thm("asmgen_exec_ireg_instr")), rw(execute)]))
  let offset = @tactics.prove(tm((
    #|∀ x : Val, ∀ n : Word[64], val_lessdef(val_offset_ptr(x, n), val_addl(x, Vlong(n)))
  )), seq([gens, cases_on("x", "Val", "val"), rw([
    thm("val_offset_ptr"), thm("val_addl"), thm("val_lessdef_iff"), thm("archi_ptr64"),
    thm("ptrofs_of_int64"), thm("integers_repr_unsigned"),
  ])]))
  lemma("asmgen_addptrofs_correct", params + neq +
    asmgen_ireg_outcome(code, "val_lessdef(val_offset_ptr(rs(Asm_IR(r1)), n), rs'(Asm_IR(rd)))", true),
    seq([
      gens, rw([thm("asmgen_addptrofs")]),
      @tactics.disch_then(ne => @tactics.thenl(@class.cond_cases_tac, @list.List([
        asmgen_ireg_choose("out", kildall_spec_at(copy_reg, addr + arg + tail + [mem]), a =>
          asmgen_ireg_finish(a, kildall_asm_rw([a[1], thm("offset_ptr_zero")]))),
        asmgen_ireg_choose("out", @bool.mp(kildall_spec_at(thm("asmgen_addimm64_correct"), args), ne),
          a => asmgen_ireg_finish(a, rw([a[1], offset]))),
      ]))),
    ]))
  lemma("asmgen_addptrofs_correct_2", params + "∀ b : Positive, ∀ ofs : Word[64], " + neq +
    "rs(Asm_IR(r1)) == Vptr(b, ofs) → " + post(code, "Vptr(b, integers_add(ofs, n))", true), seq([
      gens, cminorgen_intros(2, h => asmgen_ireg_choose("out",
        @bool.mp(kildall_spec_at(thm("asmgen_addptrofs_correct"), args), h[0]), a => {
          let value = @simp.rewrite_rule(@list.List([
            h[1], thm("val_offset_ptr"), thm("val_lessdef_iff"), @equal.gsym(@ind_types.distinctness("val")),
          ]))(a[1])
          asmgen_ireg_finish(a, @tactics.accept_tac(@equal.sym(value)))
        })),
    ]))
}

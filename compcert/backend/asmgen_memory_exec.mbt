// CompCert v3.18, riscV/Asmgenproof1.v, memory accesses.
// Copyright INRIA. See asmgen.mbt for the license.

///|
let asmgen_mem_keep : String =
  "∀ r : Asm_preg, !(r == Asm_PC) → !(r == Asm_IR(Asm_X31)) → "

///|
let asmgen_mem_regs : String = "∀ rs : Asm_regset, ∀ m : Mem, "

///|
let asmgen_mem_indexed : String = "asmgen_indexed_memory_access(mk, base, ofs, k)"

///|
let asmgen_mem_addr : String = "val_offset_ptr(rs(Asm_IR(base)), ofs)"

///|
/// The addressing prefix leaves the load or store at the head of the code.
fn asmgen_mem_prefix(code : String, addr : String) -> String {
  (
    #|(∃ b : Asm_ireg, ∃ o : Asm_offset, ∃ rs' : Asm_regset,
    $|  asmgen_exec_straight_opt(ge, tf, \{code}, rs, m, CONS(mk(b, o), k), rs', m) &&
    $|  val_offset_ptr(rs'(Asm_IR(b)), asm_eval_offset(ge, o)) == \{addr} &&
    $|  (\{asmgen_mem_keep}rs'(r) == rs(r)))
  )
}

///|
fn asmgen_mem_witness(base : String, ofs : String, regs : String) -> @tactics.Tactic raise {
  seq([base, ofs, regs].map(s => @tactics.exists_tac(@common.tm(s))))
}

///|
fn asmgen_mem_updates() -> Array[@kernel.Thm] raise {
  [
    thm("asm_nextinstr"), thm("emap_set"), thm("asm_eval_offset"), thm("asm_get0l"),
    @ind_types.injectivity("asm_preg"), @ind_types.distinctness("asm_preg"),
    @equal.gsym(@ind_types.distinctness("asm_preg")),
  ]
}

///|
/// An RV64 offset fits a single immediate, a LUI and a low field, or a
/// full-width constant. The latter two sequences both add through X31.
fn prove_asmgen_indexed_memory() -> Unit raise {
  let tm = @common.tm
  let conv = [thm("ptrofs_to_int64"), thm("ptrofs_of_int64"), thm("integers_repr_unsigned")]
  let address = @tactics.prove(tm((
    #|∀ v : Val, ∀ hi : Word[64], ∀ lo : Word[64],
    #|val_offset_ptr(val_addl(v, Vlong(hi)), lo) == val_offset_ptr(v, integers_add(hi, lo))
  )), seq([
    @tactics.gen_tac, cases_on("v", "Val", "val"),
    rw(conv + [thm("val_offset_ptr"), thm("val_addl"), thm("archi_ptr64"), thm("integers_add_assoc")]),
  ]))
  let arg = tm("ptrofs_to_int64((ofs : Word[64]))")
  let sound = @bool.spec(arg, thm("asmgen_make_immed64_sound"))
  let cases = @bool.spec(@kernel.mk_comb(tm("asmgen_make_immed64"), arg), @ind_types.cases("asmgen_immed64"))
  let two = @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(thm("asmgen_exec_straight_two"))
  let updates = asmgen_mem_updates()
  let execute = asmgen_exec_instr_rules() + updates
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let imm = "(imm : Word[64])"
  let hi = "(hi : Word[64])"
  let lo = "(lo : Word[64])"
  let rs = "(rs : Asm_regset)"
  let tmp = "Asm_IR(Asm_X31)"
  let base = "(base : Asm_ireg)"
  let first = (eq : @kernel.Thm) => @equal.sym(@simp.rewrite_rule(@list.List(conv))(
    @simp.rewrite_rule(@list.List([eq]))(sound)))
  let direct = (eq : @kernel.Thm) => seq([
    rw([eq]), rw(conv), asmgen_mem_witness(base, "Asm_Ofsimm(\{imm})", rs),
    rw(conv + [thm("asmgen_exec_straight_opt_refl"), thm("asm_eval_offset"), first(eq)]),
  ])
  let add = (large : Bool, eq : @kernel.Thm) => {
    let top = "integers_sign_ext(int_of_num(32), integers_shl(\{hi}, integers_repr(int_of_num(12))))"
    let value = if large { imm } else { top }
    let low = if large { "integers_zero" } else { lo }
    let initial = if large { "emap_set(\{tmp}, Vundef, \{rs})" } else { rs }
    let loaded = "asm_nextinstr(emap_set(\{tmp}, Vlong(\{value}), \{initial}))"
    let result = "val_addl(\{rs}(Asm_IR(\{base})), Vlong(\{value}))"
    let final_regs = "asm_nextinstr(emap_set(\{tmp}, \{result}, \{loaded}))"
    seq([
      rw([eq]), rw(conv), asmgen_mem_witness("Asm_X31", "Asm_Ofsimm(\{low})", final_regs),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([
          @tactics.match_mp_tac(thm("asmgen_exec_straight_opt_intro")),
          @tactics.match_mp_tac(two), @tactics.exists_tac(tm(loaded)), @tactics.exists_tac(tm("(m : Mem)")),
          kildall_asm_rw(execute),
        ]),
        seq([strip, kildall_asm_rw(updates + conv + [address, thm("integers_add_zero"), first(eq)])]),
      ])),
    ])
  }
  lemma("asmgen_indexed_memory_access_correct", asmgen_exec_args + asmgen_memory_ctor + asmgen_base_offset +
    "∀ k : Asm_code, " + asmgen_mem_regs + "!(base == Asm_X31) → " +
    asmgen_mem_prefix(asmgen_mem_indexed, asmgen_mem_addr), seq([
      @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_tac, rw([thm("asmgen_indexed_memory_access")]),
      @tactics.disj_cases_then2(
        @tactics.x_choose_then(tm(imm))(direct),
        @tactics.disj_cases_then2(
          @tactics.x_choose_then(tm(hi))(@tactics.x_choose_then(tm(lo))(eq => add(false, eq))),
          @tactics.x_choose_then(tm(imm))(eq => add(true, eq)),
        ),
      )(cases),
    ]))
}

///|
fn asmgen_mem_instr(load : Bool, reg : String, chunk : String) -> String {
  let action = if load { "load" } else { "store" }
  (
    #|(∀ b : Asm_ireg, ∀ o : Asm_offset, ∀ rr : Asm_regset,
    $|  asm_exec_instr(ge, tf, mk(b, o), rr, m) == asm_exec_\{action}(ge, \{chunk}, rr, m, \{reg}, b, o))
  )
}

///|
fn asmgen_mem_action(load : Bool, chunk : String, addr : String, reg : String) -> String {
  if load {
    "mem_loadv(\{chunk}, m, \{addr}) == SOME(v)"
  } else {
    "mem_storev(\{chunk}, m, \{addr}, rs(\{reg})) == SOME(m')"
  }
}

///|
fn asmgen_mem_run(load : Bool, code : String, reg : String) -> String {
  let run = "asmgen_exec_straight(ge, tf, \{code}, rs, m, k, rs', "
  let result = if load { "m) && rs'(\{reg}) == v && " } else { "m') && " }
  let except = if load { "!(r == \{reg}) → " } else { "" }
  "(∃ rs' : Asm_regset, " + run + result + "(" + asmgen_mem_keep + except + "rs'(r) == rs(r)))"
}

///|
fn asmgen_mem_value(load : Bool) -> String {
  if load { "∀ v : Val, " } else { "∀ m' : Mem, " }
}

///|
/// Both indexed and general accesses finish with the same instruction.
/// Store sources must survive the prefix. Load destinations may be X31.
fn asmgen_mem_finish(
  load : Bool, prefix : @kernel.Thm, exec : @kernel.Thm, action : @kernel.Thm, safe : Array[@kernel.Thm],
) -> @tactics.Tactic raise {
  let before = "(rs2 : Asm_regset)"
  stacking_choose(["(b : Asm_ireg)", "(ofs2 : Asm_offset)", before], prefix, facts => {
    let fields = @bool.conjuncts_rule(facts).to_array()
    let run = cminorgen_apply("asmgen_exec_straight_opt_right", [fields[0]])
    let keep = fields[2]
    let rhs = if load { "emap_set((rd : Asm_preg), (v : Val), \{before})" } else { before }
    let rules = if load { [thm("asm_exec_load")] } else { [thm("asm_exec_store"), rtlgen_apply(keep, safe)] }
    let updates = asmgen_mem_updates() + [safe[0], @equal.gsym(safe[0])]
    seq([
      @tactics.exists_tac(@common.tm("asm_nextinstr(\{rhs})")),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([
          @tactics.match_mp_tac(run), @tactics.match_mp_tac(@bool.conjunct1(thm("asmgen_exec_straight_rules"))),
          rw(rules + [exec, fields[1], action]), rw(updates),
        ]),
        seq([@tactics.repeat_tac(@tactics.strip_tac), kildall_asm_rw(updates), op_meson([keep])]),
      ])),
    ])
  })
}

///|
fn prove_asmgen_indexed_access() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let state = ["(ge : Asm_genv)", "(tf : Asm_function)"]
  let params = state + [
    "(mk : (Asm_ireg, Asm_offset) -> Asm_instruction)", "(base : Asm_ireg)",
    "(ofs : Word[64])", "(k : Asm_code)", "(rs : Asm_regset)", "(m : Mem)",
  ]
  let ready = kildall_spec_at(thm("asmgen_indexed_memory_access_correct"), params)
  let head = asmgen_exec_args + "∀ chunk : Memory_chunk, " + asmgen_memory_ctor
  let k = "∀ k : Asm_code, "
  for load in [true, false] {
    let name = if load { "load" } else { "store" }
    let r = if load { "rd" } else { "r1" }
    let extra = if load { "" } else { "!(r1 == Asm_IR(Asm_X31)) → " }
    let args = head + "∀ \{r} : Asm_preg, ∀ m : Mem, " + asmgen_mem_instr(load, r, "chunk") + " → ("
    lemma("asmgen_indexed_" + name + "_access_correct", args + asmgen_base_offset + k +
      "∀ rs : Asm_regset, " + asmgen_mem_value(load) +
      asmgen_mem_action(load, "chunk", asmgen_mem_addr, r) + " → !(base == Asm_X31) → " + extra +
      "!(\{r} == Asm_PC) → " + asmgen_mem_run(load, asmgen_mem_indexed, r) + ")", seq([
        gens, @tactics.disch_then(exec => seq([
          gens, cminorgen_intros(if load { 3 } else { 4 }, h => {
            let safe = if load { [h[2]] } else { [h[3], h[2]] }
            asmgen_mem_finish(load, @bool.mp(ready, h[1]), exec, h[0], safe)
          }),
        ])),
      ]))
  }
}

///|
fn prove_asmgen_ptr_access() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ptr = [thm("mptr"), thm("archi_ptr64")]
  let preg = @ind_types.distinctness("asm_preg")
  for load in [true, false] {
    let name = if load { "load" } else { "store" }
    let reg = if load { "dst" } else { "src" }
    let r = "Asm_IR(\{reg})"
    let code = if load { "asmgen_loadind_ptr(base, ofs, dst, k)" } else { "asmgen_storeind_ptr(src, base, ofs, k)" }
    let extra = if load { "" } else { "!(src == Asm_X31) → " }
    let arg = "(\{reg} : Asm_ireg)"
    let op = if load { "Asm_Pld" } else { "Asm_Psd" }
    let indexed = kildall_spec_at(thm("asmgen_indexed_" + name + "_access_correct"), [
      "(ge : Asm_genv)", "(tf : Asm_function)", "mptr", "\{op}(\{arg})", "Asm_IR(\{arg})", "(m : Mem)",
    ])
    let exec = @tactics.prove(@basics.dest_imp(@kernel.concl(indexed)).0, rw(asmgen_exec_instr_rules() + ptr))
    let rule = @bool.mp(indexed, exec)
    lemma("asmgen_" + name + "ind_ptr_correct", asmgen_exec_args + asmgen_base_offset +
      "∀ \{reg} : Asm_ireg, ∀ k : Asm_code, " + asmgen_mem_regs + asmgen_mem_value(load) +
      asmgen_mem_action(load, "mptr", asmgen_mem_addr, r) + " → !(base == Asm_X31) → " + extra +
      asmgen_mem_run(load, code, r), seq([
        gens, cminorgen_intros(if load { 2 } else { 3 }, h => seq([
          rw([thm("asmgen_" + name + "ind_ptr")]),
          @tactics.match_accept_tac(@simp.rewrite_rule(@list.List([
            preg, @equal.gsym(preg), @ind_types.injectivity("asm_preg"),
          ] + h))(rtlgen_apply(rule, [h[0], h[1]]))),
        ])),
      ]))
  }
}

///|
fn prove_asmgen_memory_exec() -> Unit raise {
  prove_asmgen_indexed_memory()
  prove_asmgen_indexed_access()
  prove_asmgen_ptr_access()
}

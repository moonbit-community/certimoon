// CompCert v3.18, riscV/Asmgenproof1.v. See asmgen.mbt for the license.

///|
test "Asmgen takes and falls through a branch after loading 2048 into X31" {
  @compcert_backend.load()
  let tm = @common.tm
  let th = @compcert_backend.thm
  let preg = @ind_types.distinctness("asm_preg")
  let vals = @ind_types.distinctness("val")
  let reduce = @tactics.conv_tac(asmgen_eval([
    "asm_exec_instr", "asm_exec_word", "asm_exec_long", "asm_exec_jump",
    "asm_get0w", "asm_nextinstr", "asm_eval_branch", "asm_goto_label",
    "asm_label_pos", "asm_fn_code", "asm_is_label", "eval_condition",
    "val_cmp_bool", "val_cmpu_bool", "integers_cmp", "integers_cmpu",
    "val_offset_ptr", "val_add", "emap_set", "asmgen_agree", "val_lessdef_iff",
  ].map(th) + [
    @lists.thm("MAP"), @ind_types.injectivity("asm_preg"), preg, @equal.gsym(preg),
    @equal.gsym(@ind_types.distinctness("asm_ireg")), vals, @equal.gsym(vals),
  ]))
  let prove = (s : String) => @tactics.prove(tm(s), reduce) catch {
    e => raise Failure(s + " failed with " + e.to_string())
  }
  let cond = "Ccompimm(Ceq, word(2048))"
  let first = "Asm_Pluiw(Asm_X31, word(1))"
  let second = "Asm_Paddiw(Asm_X31, Asm_X(Asm_X31), word_neg(word(2048)))"
  let jump = "Asm_Pbeqw(Asm_X(Asm_X10), Asm_X(Asm_X31), XH)"
  // False reaches the move at PC 3. True skips it and the label at PC 4.
  let tail = "[Asm_Pmv(Asm_X11, Asm_X10), Asm_Plabel(XH)]"
  let code = "CONS(\{first}, CONS(\{second}, CONS(\{jump}, \{tail})))"
  let tf = "Asm_Mkfunction(signature_main, \{code})"
  let tr = prove("asmgen_transl_cbranch(\{cond}, [R10], XH, \{tail}) == OK(\{code})")
  let sp = "Vptr(XO(XH), word(0))"
  let pc = (n : Int, rs : String) => "emap_set(Asm_PC, Vptr(XH, word(\{n})), \{rs})"
  let set = (reg : Int, n : Int, rs : String) => "emap_set(Asm_IR(Asm_X\{reg}), Vint(word(\{n})), \{rs})"
  let ge = "(ge : Asm_genv)"
  for (input, b, dest, theorem) in [(2048, "T", 5, "true"), (2047, "F", 3, "false")] {
    let base = "emap_set(Asm_IR(Asm_X2), \{sp}, (r : Asm_preg) => Vundef)"
    let rs = pc(0, set(10, input, base))
    let ms = "((r : Mreg) => \{rs}(asm_preg_of(r)))"
    let eval = prove("eval_condition(\{cond}, MAP(\{ms}, [R10]), mem_empty) == SOME(\{b})")
    let agree = prove("asmgen_agree(\{ms}, \{sp}, \{rs})")
    let mut result = @bool.specl(@list.List([
      ge, tf, cond, "[R10]", "XH", tail, code, "mem_empty", ms, sp, rs, "mem_empty",
    ].map(tm)), th("asmgen_transl_cbranch_correct_" + theorem))
    for fact in [tr, eval, agree, @bool.spec(tm("mem_empty"), th("mem_extends_refl"))] {
      result = @bool.mp(result, fact)
    }
    let branch = @bool.gen(tm(ge), result)
    assert_true(@kernel.hyp(branch).is_empty())
    assert_true(@kernel.frees(@kernel.concl(branch)).is_empty())

    // Check the concrete states independently of the existential theorem.
    let r1 = pc(1, set(31, 4096, rs))
    let r2 = pc(2, set(31, 2048, r1))
    let r3 = pc(dest, r2)
    for (i, before, after) in [(first, rs, r1), (second, r1, r2), (jump, r2, r3)] {
      ignore(prove((
        $|∀ ge : Asm_genv, asm_exec_instr(ge, \{tf}, \{i}, \{before}, mem_empty) ==
        $|Asm_Next(\{after}, mem_empty)
      )))
    }
    ignore(prove((
      $|\{r3}(Asm_IR(Asm_X10)) == Vint(word(\{input})) &&
      $|\{r3}(Asm_IR(Asm_X2)) == \{sp} &&
      $|\{r3}(Asm_IR(Asm_X31)) == Vint(word(2048)) &&
      $|\{r3}(Asm_PC) == Vptr(XH, word(\{dest}))
    )))
  }
}

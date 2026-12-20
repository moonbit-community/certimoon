// CompCert v3.18, riscV/Asmgenproof1.v. See asmgen.mbt for the license.

///|
/// Positive zero comes from a conversion of X0. Negative zero must retain
/// its sign bit, so Asmgen loads the literal and clobbers X31 instead.
test "Asmgen executes both signs of zero at both floating point widths" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let reduce = @tactics.conv_tac(asmgen_eval(asmgen_op_rules() + [
    "asm_exec_instr", "asm_exec_word", "asm_exec_long", "asm_exec_jump", "asm_exec_memory",
    "asm_exec_single", "asm_exec_double", "asm_exec_pseudo", "asm_get0w", "val_maketotal",
    "eval_operation", "eval_operation_with_symbols", "val_floatofint", "val_singleofint",
    "float_of_int", "float32_of_int",
  ].map(th) + [@lists.thm("MAP")]))
  let prove = (s : String) => @tactics.prove(tm(s), reduce) catch {
    e => raise Failure(s + " failed with " + e.to_string())
  }
  let ge = "(ge : Asm_genv)"
  let tf = "(tf : Asm_function)"
  let rs = "(rs : Asm_regset)"
  let m = "(m : Mem)"
  let reloc = "((id : Positive) => F)"
  let k = "[Asm_Plabel(XH)]"
  for (kind, width, load, sign) in [
    ("float", "d", "fi", "9223372036854775808"),
    ("single", "s", "si", "2147483648"),
  ] {
    for bits in ["0", sign] {
      let v = "V\{kind}(word(\{bits}))"
      let op = "O\{kind}const(word(\{bits}))"
      let ins = if bits == "0" {
        "Asm_Pfcvt\{width}w(Asm_F8, Asm_X0)"
      } else {
        "Asm_Pload\{load}(Asm_F8, word(\{bits}))"
      }
      let code = "CONS(\{ins}, \{k})"
      let tr = prove("asmgen_transl_op(\{reloc}, \{op}, NIL, F8, \{k}) == OK(\{code})")
      let ev = prove((
        $|eval_operation(\{ge}, \{rs}(Asm_IR(Asm_X2)), \{op}, MAP(\{rs}, MAP(asm_preg_of, NIL)), \{m}) == SOME(\{v})
      ))
      let rule = @bool.specl(@list.List([
        ge, tf, reloc, op, "(NIL : List[Mreg])", "F8", k, rs, m, v, code,
      ].map(tm)), th("asmgen_transl_op_correct"))
      let run = @bool.gen_all(@bool.mp(@bool.mp(rule, tr), ev))
      assert_true(@kernel.hyp(run).is_empty())
      assert_true(@kernel.frees(@kernel.concl(run)).is_empty())
      let base = if bits == "0" { rs } else { "emap_set(Asm_IR(Asm_X31), Vundef, \{rs})" }
      asmgen_immediate_check(reduce, (
        $|∀ ge : Asm_genv, ∀ tf : Asm_function, ∀ rs : Asm_regset, ∀ m : Mem,
        $|asm_exec_instr(ge, tf, \{ins}, rs, m) ==
        $|  Asm_Next(asm_nextinstr(emap_set(Asm_FR(Asm_F8), \{v}, \{base})), m)
      ))
    }
  }
}

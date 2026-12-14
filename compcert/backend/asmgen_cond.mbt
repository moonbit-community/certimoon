// CompCert's riscV/Asmgen.v (v3.18), by Xavier Leroy, INRIA, and Prashanth
// Mundkur, SRI International. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. Mundkur's contributions are reused and
// adapted under a Contributor License Agreement between SRI and INRIA.
//
// Integer comparisons use Asm_X to inject a register into Asm_ireg0.
// A floating comparison returns its instruction and the polarity of the
// result. Negated tests reverse the polarity even for unordered operands.

///|
let asmgen_int_cmps : Array[(String, String, String)] = [
  ("32", "s", "Ccomp"), ("32", "u", "Ccompu"),
  ("64", "s", "Ccompl"), ("64", "u", "Ccomplu"),
]

///|
fn define_asmgen_cond() -> Unit raise {
  let invert = "Asm_Pxoriw(rd, Asm_X(rd), integers_one)"
  let cmp = "∀ cmp : Comparison, "
  let regs = "∀ r1 : Asm_ireg0, ∀ r2 : Asm_ireg0, "
  let rd = "∀ rd : Asm_ireg, "
  let k = "∀ k : Asm_code, "
  for (bits, sign, _) in asmgen_int_cmps {
    let suffix = if bits == "32" { "w" } else { "l" }
    let order = if sign == "s" { suffix } else { "u" + suffix }
    let branch = "asmgen_transl_cbranch_int" + bits + sign
    def(branch, cmp + regs + (
      $|∀ lbl : Asm_label, \{branch}(cmp, r1, r2, lbl) ==
      $|  (match cmp {
      $|    Ceq => Asm_Pbeq\{suffix}(r1, r2, lbl);
      $|    Cne => Asm_Pbne\{suffix}(r1, r2, lbl);
      $|    Clt => Asm_Pblt\{order}(r1, r2, lbl);
      $|    Cle => Asm_Pbge\{order}(r2, r1, lbl);
      $|    Cgt => Asm_Pblt\{order}(r2, r1, lbl);
      $|    Cge => Asm_Pbge\{order}(r1, r2, lbl)
      $|  })
    ))
    let cond = "asmgen_transl_cond_int" + bits + sign
    def(cond, cmp + rd + regs + k + (
      $|\{cond}(cmp, rd, r1, r2, k) ==
      $|  (match cmp {
      $|    Ceq => CONS(Asm_Pseq\{suffix}(rd, r1, r2), k);
      $|    Cne => CONS(Asm_Psne\{suffix}(rd, r1, r2), k);
      $|    Clt => CONS(Asm_Pslt\{order}(rd, r1, r2), k);
      $|    Cle => CONS(Asm_Pslt\{order}(rd, r2, r1), CONS(\{invert}, k));
      $|    Cgt => CONS(Asm_Pslt\{order}(rd, r2, r1), k);
      $|    Cge => CONS(Asm_Pslt\{order}(rd, r1, r2), CONS(\{invert}, k))
      $|  })
    ))
    let imm = "asmgen_transl_condimm_int" + bits + sign
    let max_signed = "two_power_nat(\{if bits == "32" { "31" } else { "63" }}) - int_of_num(1)"
    let xor = "asmgen_xorimm\{bits}(rd, r1, n, \{cond}(cmp, rd, Asm_X(rd), Asm_X0, k))"
    let special = if sign == "s" {
      (
        $|Ceq => \{xor};
        $|Cne => \{xor};
        $|Clt => asmgen_sltimm\{bits}(rd, r1, n, k);
        $|Cle => if integers_eq(n, integers_repr(\{max_signed})) {
        #|         asmgen_loadimm32(rd, integers_one, k)
        $|       } else { asmgen_sltimm\{bits}(rd, r1, integers_add(n, integers_one), k) };
      )
    } else {
      "Clt => asmgen_sltuimm\{bits}(rd, r1, n, k);"
    }
    def(imm, cmp + rd + "∀ r1 : Asm_ireg, ∀ n : Word[\{bits}], " + k + (
      $|\{imm}(cmp, rd, r1, n, k) ==
      $|  (if integers_eq(n, integers_zero) { \{cond}(cmp, rd, Asm_X(r1), Asm_X0, k) }
      $|   else { match cmp {
      $|     \{special}
      $|     other => asmgen_loadimm\{bits}(Asm_X31, n, \{cond}(cmp, rd, Asm_X(r1), Asm_X(Asm_X31), k))
      $|   } })
    ))
  }
  for (ty, suffix) in [("float", "d"), ("single", "s")] {
    let name = "asmgen_transl_cond_" + ty
    def(name, cmp + rd + (
      $|∀ f1 : Asm_freg, ∀ f2 : Asm_freg, \{name}(cmp, rd, f1, f2) ==
      $|  (match cmp {
      $|    Ceq => (Asm_Pfeq\{suffix}(rd, f1, f2), T);
      $|    Cne => (Asm_Pfeq\{suffix}(rd, f1, f2), F);
      $|    Clt => (Asm_Pflt\{suffix}(rd, f1, f2), T);
      $|    Cle => (Asm_Pfle\{suffix}(rd, f1, f2), T);
      $|    Cgt => (Asm_Pflt\{suffix}(rd, f2, f1), T);
      $|    Cge => (Asm_Pfle\{suffix}(rd, f2, f1), T)
      $|  })
    ))
  }
  // Check arity first, then project registers in source order.
  let bind1 = "bind(asmgen_ireg_of(a1), (r1 : Asm_ireg) => "
  let bind2 = bind1 + "bind(asmgen_ireg_of(a2), (r2 : Asm_ireg) => "
  let bindf = "bind(asmgen_freg_of(a1), (r1 : Asm_freg) => bind(asmgen_freg_of(a2), (r2 : Asm_freg) => "
  let pair = "CONS(a1, CONS(a2, NIL))"
  for branch in [true, false] {
    let arms = []
    for (bits, sign, ctor) in asmgen_int_cmps {
      let cond = "asmgen_transl_cond_int" + bits + sign
      let imm = "asmgen_transl_condimm_int" + bits + sign
      let jump = (r : String) => "CONS(asmgen_transl_cbranch_int\{bits}\{sign}(c, Asm_X(r1), \{r}, lbl), k)"
      let two = if branch { jump("Asm_X(r2)") } else { "\{cond}(c, rd, Asm_X(r1), Asm_X(r2), k)" }
      let one = if branch {
        (
          $|if integers_eq(n, integers_zero) { \{jump("Asm_X0")} }
          $|else { asmgen_loadimm\{bits}(Asm_X31, n, \{jump("Asm_X(Asm_X31)")}) }
        )
      } else { "\{imm}(c, rd, r1, n, k)" }
      arms.push("(\{ctor}(c), \{pair}) => \{bind2}OK(\{two})));")
      arms.push("(\{ctor}imm(c, n), CONS(a1, NIL)) => \{bind1}OK(\{one}));")
    }
    for (ty, ctor) in [("float", "compf"), ("single", "compfs")] {
      let dest = if branch { "Asm_X31" } else { "rd" }
      let indicator = "asmgen_transl_cond_\{ty}(c, \{dest}, r1, r2)"
      for negated in [false, true] {
        let prefix = if negated { "Cnot" } else { "C" }
        let normal = if negated { "!SND(\{indicator})" } else { "SND(\{indicator})" }
        let rest = if branch {
          (
            $|CONS((if \{normal} { Asm_Pbnew(Asm_X(Asm_X31), Asm_X0, lbl) }
            $|      else { Asm_Pbeqw(Asm_X(Asm_X31), Asm_X0, lbl) }), k)
          )
        } else { "(if \{normal} { k } else { CONS(\{invert}, k) })" }
        arms.push("(\{prefix}\{ctor}(c), \{pair}) => \{bindf}OK(CONS(FST(\{indicator}), \{rest}))));")
      }
    }
    let name = if branch { "asmgen_transl_cbranch" } else { "asmgen_transl_cond_op" }
    let args = if branch { "∀ args : List[Mreg], ∀ lbl : Asm_label, " } else { rd + "∀ args : List[Mreg], " }
    let params = if branch { "args, lbl" } else { "rd, args" }
    let error = @lib.coq_string(if branch { "Asmgen.transl_cond_branch" } else { "Asmgen.transl_cond_op" })
    def(name, "∀ cond : Condition, " + args + k + (
      $|\{name}(cond, \{params}, k) ==
      $|  (match (cond, args) {
      $|    \{arms.join("\n")}
      $|    other => Error(msg(\{error}))
      $|  })
    ))
  }
}

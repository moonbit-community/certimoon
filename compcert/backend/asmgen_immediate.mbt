// CompCert's riscV/Asmgen.v (v3.18), by Xavier Leroy, INRIA, and Prashanth
// Mundkur, SRI International. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. Mundkur's contributions are reused and
// adapted under a Contributor License Agreement between SRI and INRIA.
//
// Sign-extending the low 12 bits before subtracting them accounts for
// the carry into the upper 20 bits. On RV64 the pair is usable only when
// sign extension of the LUI result and the low addend recover the input.

///|
let asmgen_imm_ops : Array[(String, String)] = [
  ("add", "addi"), ("and", "andi"), ("or", "ori"),
  ("xor", "xori"), ("slt", "slti"), ("sltu", "sltiu"),
]

///|
fn asmgen_opimm_params(bits : String) -> String {
  (
    #|∀ op : (Asm_ireg, Asm_ireg0, Asm_ireg0) -> Asm_instruction,
    $|∀ opimm : (Asm_ireg, Asm_ireg0, Word[\{bits}]) -> Asm_instruction,
    $|∀ rd : Asm_ireg, ∀ rs : Asm_ireg, ∀ n : Word[\{bits}], ∀ k : Asm_code,
  )
}

///|
fn define_asmgen_immediate() -> Unit raise {
  datatype("asmgen_immed32", (
    #|enum Asmgen_immed32 {
    #|  Asmgen_Imm32_single(Word[32]);
    #|  Asmgen_Imm32_pair(Word[32], Word[32])
    #|}
  ))
  datatype("asmgen_immed64", (
    #|enum Asmgen_immed64 {
    #|  Asmgen_Imm64_single(Word[64]);
    #|  Asmgen_Imm64_pair(Word[64], Word[64]);
    #|  Asmgen_Imm64_large(Word[64])
    #|}
  ))
  def("asmgen_make_immed32", (
    #|∀ n : Word[32], asmgen_make_immed32(n) ==
    #|  ((lo : Word[32]) =>
    #|    if integers_eq(n, lo) { Asmgen_Imm32_single(n) }
    #|    else { Asmgen_Imm32_pair(integers_shru(integers_sub(n, lo), integers_repr(int_of_num(12))), lo) }
    #|  )(integers_sign_ext(int_of_num(12), n))
  ))
  def("asmgen_make_immed64", (
    #|∀ n : Word[64], asmgen_make_immed64(n) ==
    #|  ((lo : Word[64]) =>
    #|    if integers_eq(n, lo) { Asmgen_Imm64_single(lo) }
    #|    else {
    #|      ((hi : Word[64]) =>
    #|        if integers_eq(n, integers_add(integers_sign_ext(int_of_num(32),
    #|            integers_shl(hi, integers_repr(int_of_num(12)))), lo)) {
    #|          Asmgen_Imm64_pair(hi, lo)
    #|        } else { Asmgen_Imm64_large(n) }
    #|      )(integers_zero_ext(int_of_num(20), integers_shru(integers_sub(n, lo), integers_repr(int_of_num(12)))))
    #|    }
    #|  )(integers_sign_ext(int_of_num(12), n))
  ))
  for (bits, suffix) in [("32", "w"), ("64", "l")] {
    let word = "Word[\{bits}]"
    let lui = "Asm_Plui\{suffix}(r, hi)"
    let addi = "Asm_Paddi\{suffix}"
    let temp = "CONS(op(rd, Asm_X(rs), Asm_X(Asm_X31)), k)"
    def("asmgen_load_hilo" + bits, (
      $|∀ r : Asm_ireg, ∀ hi : \{word}, ∀ lo : \{word}, ∀ k : Asm_code,
      $|asmgen_load_hilo\{bits}(r, hi, lo, k) ==
      $|  (if integers_eq(lo, integers_zero) { CONS(\{lui}, k) }
      $|   else { CONS(\{lui}, CONS(\{addi}(r, Asm_X(r), lo), k)) })
    ))
    let large_load = if bits == "64" { "; Asmgen_Imm64_large(imm) => CONS(Asm_Ploadli(r, imm), k)" } else { "" }
    def("asmgen_loadimm" + bits, (
      $|∀ r : Asm_ireg, ∀ n : \{word}, ∀ k : Asm_code,
      $|asmgen_loadimm\{bits}(r, n, k) ==
      $|  (match asmgen_make_immed\{bits}(n) {
      $|    Asmgen_Imm\{bits}_single(imm) => CONS(\{addi}(r, Asm_X0, imm), k);
      $|    Asmgen_Imm\{bits}_pair(hi, lo) => asmgen_load_hilo\{bits}(r, hi, lo, k)\{large_load}
      $|  })
    ))
    let large_op = if bits == "64" { "; Asmgen_Imm64_large(imm) => CONS(Asm_Ploadli(Asm_X31, imm), \{temp})" } else { "" }
    def("asmgen_opimm" + bits, asmgen_opimm_params(bits) + (
      $|asmgen_opimm\{bits}(op, opimm, rd, rs, n, k) ==
      $|  (match asmgen_make_immed\{bits}(n) {
      $|    Asmgen_Imm\{bits}_single(imm) => CONS(opimm(rd, Asm_X(rs), imm), k);
      $|    Asmgen_Imm\{bits}_pair(hi, lo) => asmgen_load_hilo\{bits}(Asm_X31, hi, lo, \{temp})\{large_op}
      $|  })
    ))
    for (op, opimm) in asmgen_imm_ops {
      let name = "asmgen_\{op}imm\{bits}"
      def(name, (
        $|∀ rd : Asm_ireg, ∀ rs : Asm_ireg, ∀ n : \{word}, ∀ k : Asm_code,
        $|\{name}(rd, rs, n, k) == asmgen_opimm\{bits}(Asm_P\{op}\{suffix}, Asm_P\{opimm}\{suffix}, rd, rs, n, k)
      ))
    }
  }
  // Ptrofs.to_int64 is the identity on RV64.
  def("asmgen_addptrofs", (
    #|∀ rd : Asm_ireg, ∀ rs : Asm_ireg, ∀ n : Word[64], ∀ k : Asm_code,
    #|asmgen_addptrofs(rd, rs, n, k) ==
    #|  (if n == integers_zero { CONS(Asm_Pmv(rd, rs), k) } else { asmgen_addimm64(rd, rs, n, k) })
  ))
}

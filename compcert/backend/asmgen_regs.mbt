// CompCert's riscV/Asmgen.v (v3.18), by Xavier Leroy, INRIA, and Prashanth
// Mundkur, SRI International. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. Mundkur's contributions are reused and
// adapted under a Contributor License Agreement between SRI and INRIA.

///|
fn define_asmgen_regs() -> Unit raise {
  for (name, cls) in [("ireg_of", "Asm_IR"), ("freg_of", "Asm_FR")] {
    let error = @lib.coq_string("Asmgen." + name)
    def("asmgen_" + name, (
      $|∀ r : Mreg, asmgen_\{name}(r) ==
      $|  (match asm_preg_of(r) { \{cls}(mr) => OK(mr); other => Error(msg(\{error})) })
    ))
  }
}

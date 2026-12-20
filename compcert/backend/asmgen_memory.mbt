// CompCert v3.18, riscV/Asmgen.v, stack and general memory accesses.
// See asmgen.mbt for the license. The target is RV64, so stack pointers
// and pointer loads and stores use the 64-bit cases.

///|
let asmgen_memory_ctor : String = "∀ mk : (Asm_ireg, Asm_offset) -> Asm_instruction, "

///|
let asmgen_base_offset : String = "∀ base : Asm_ireg, ∀ ofs : Word[64], "

///|
let asmgen_addr_args : String = "∀ addr : Addressing, ∀ args : List[Mreg], "

///|
fn define_asmgen_memory() -> Unit raise {
  let k = "∀ k : Asm_code, "
  let base = asmgen_base_offset
  let addr = asmgen_addr_args
  let mk = asmgen_memory_ctor
  let ty = "∀ ty : Typ, "
  let dst = "∀ dst : Mreg, "
  let src = "∀ src : Mreg, "
  let failure = (name : String) => "Error(msg(" + @lib.coq_string("Asmgen." + name) + "))"
  def("asmgen_indexed_memory_access", mk + base + k + (
    #|asmgen_indexed_memory_access(mk, base, ofs, k) ==
    #|  (match asmgen_make_immed64(ptrofs_to_int64(ofs)) {
    #|    Asmgen_Imm64_single(imm) => CONS(mk(base, Asm_Ofsimm(ptrofs_of_int64(imm))), k);
    #|    Asmgen_Imm64_pair(hi, lo) =>
    #|      CONS(Asm_Pluil(Asm_X31, hi), CONS(Asm_Paddl(Asm_X31, Asm_X(base), Asm_X(Asm_X31)),
    #|        CONS(mk(Asm_X31, Asm_Ofsimm(ptrofs_of_int64(lo))), k)));
    #|    Asmgen_Imm64_large(imm) =>
    #|      CONS(Asm_Ploadli(Asm_X31, imm), CONS(Asm_Paddl(Asm_X31, Asm_X(base), Asm_X(Asm_X31)),
    #|        CONS(mk(Asm_X31, Asm_Ofsimm(integers_zero)), k)))
    #|  })
  ))
  // Stack slots can also hold untyped values. A Tany64 slot may be
  // accessed through either register class.
  for (name, args, reg, op) in [
    ("loadind", base + ty + dst + k + "asmgen_loadind(base, ofs, ty, dst, k)", "dst", "l"),
    ("storeind", src + base + ty + k + "asmgen_storeind(src, base, ofs, ty, k)", "src", "s"),
  ] {
    let cases = [
      ("Tint", "IR", "P\{op}w"), ("Tlong", "IR", "P\{op}d"),
      ("Tsingle", "FR", "Pf\{op}s"), ("Tfloat", "FR", "Pf\{op}d"),
      ("Tany32", "IR", "P\{op}w_a"), ("Tany64", "IR", "P\{op}d_a"),
      ("Tany64", "FR", "Pf\{op}d_a"),
    ].map(row => {
      let (ty, cls, instr) = row
      "(\{ty}, Asm_\{cls}(r)) => OK(asmgen_indexed_memory_access(Asm_\{instr}(r), base, ofs, k))"
    })
    def("asmgen_" + name, args + " == (match (ty, asm_preg_of(\{reg})) { " +
      cases.join("; ") + "; other => \{failure(name)} })")
  }
  def("asmgen_loadind_ptr", base + "∀ dst : Asm_ireg, " + k + (
    #|asmgen_loadind_ptr(base, ofs, dst, k) == asmgen_indexed_memory_access(Asm_Pld(dst), base, ofs, k)
  ))
  def("asmgen_storeind_ptr", "∀ src : Asm_ireg, " + base + k + (
    #|asmgen_storeind_ptr(src, base, ofs, k) == asmgen_indexed_memory_access(Asm_Psd(src), base, ofs, k)
  ))
  def("asmgen_transl_memory_access", mk + addr + k + (
    #|asmgen_transl_memory_access(mk, addr, args, k) == (match (addr, args) {
    #|  (Aindexed(ofs), CONS(a1, NIL)) => bind(asmgen_ireg_of(a1), (rs : Asm_ireg) =>
    #|     OK(asmgen_indexed_memory_access(mk, rs, ofs, k)));
    #|  (Aglobal(id, ofs), NIL) => OK(CONS(Asm_Ploadsymbol_high(Asm_X31, id, ofs),
    #|     CONS(mk(Asm_X31, Asm_Ofslow(id, ofs)), k)));
    #|  (Ainstack(ofs), NIL) => OK(asmgen_indexed_memory_access(mk, Asm_X2, ofs, k));
    $|  other => \{failure("transl_memory_access")}
    #|})
  ))
  // Stores arrive after Stacking's signed-to-unsigned simplification.
  let chunk = "∀ chunk : Memory_chunk, "
  for (name, args, reg, instructions) in [
    ("transl_load", dst, "dst", [
      ("Mint8signed", "Plb"), ("Mint8unsigned", "Plbu"), ("Mint16signed", "Plh"),
      ("Mint16unsigned", "Plhu"), ("Mint32", "Plw"), ("Mint64", "Pld"),
      ("Mfloat32", "Pfls"), ("Mfloat64", "Pfld"),
    ]),
    ("transl_store", src, "src", [
      ("Mint8unsigned", "Psb"), ("Mint16unsigned", "Psh"), ("Mint32", "Psw"), ("Mint64", "Psd"),
      ("Mfloat32", "Pfss"), ("Mfloat64", "Pfsd"),
    ]),
  ] {
    let cases = instructions.map(row => {
      let (chunk, insn) = row
      let cls = if chunk.has_prefix("Mfloat") { "freg" } else { "ireg" }
      "\{chunk} => bind(asmgen_\{cls}_of(\{reg}), (r : Asm_\{cls}) => " +
      "asmgen_transl_memory_access(Asm_\{insn}(r), addr, args, k))"
    })
    def("asmgen_" + name, chunk + addr + args + k +
      "asmgen_\{name}(chunk, addr, args, \{reg}, k) == (match chunk { " +
      cases.join("; ") + "; other => \{failure(name)} })")
  }
}

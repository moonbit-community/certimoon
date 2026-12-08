// CompCert's riscV/Asm.v (v3.18), by Xavier Leroy, INRIA, and Prashanth
// Mundkur, SRI International. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. Mundkur's contributions are reused and
// adapted under a Contributor License Agreement between SRI and INRIA.
//
// All constructors have the Asm_ prefix because HOL shares their namespace.
// X, IR and FR are explicit coercions. SP and RA are Asm_X2 and Asm_X1.
// The equality decision procedures and PregEq use HOL equality. Pregmap
// specializes EMap to Asm_preg. find_instr reuses list_nth_z with its
// arguments reversed. Ptrofs is Word[64] and the function record
// is a datatype with projections.
// asm_exec.mbt makes ge explicit and realizes low_half and high_half by
// projecting an opaque inhabitant of a subtype. asm_step.mbt makes ge
// explicit and uses genv_to_senv for builtin arguments and external calls.
// asm_determ.mbt proves determinacy. Coq has no receptiveness theorem here.
// is_label_correct waits for Asmgen's label proofs. All instruction cases,
// including the Stuck cases for instructions Asmgen does not emit, are kept.

///|
fn define_asm() -> Unit raise {
  let iregs = Array::makei(31, i => "Asm_X" + (i + 1).to_string())
  let fregs = Array::makei(32, i => "Asm_F" + i.to_string())
  datatype("asm_ireg", "enum Asm_ireg { " + iregs.join("; ") + " }")
  datatype("asm_ireg0", "enum Asm_ireg0 { Asm_X0; Asm_X(Asm_ireg) }")
  datatype("asm_freg", "enum Asm_freg { " + fregs.join("; ") + " }")
  datatype("asm_preg", "enum Asm_preg { Asm_IR(Asm_ireg); Asm_FR(Asm_freg); Asm_PC }")
  datatype("asm_offset", "enum Asm_offset { Asm_Ofsimm(Word[64]); Asm_Ofslow(Positive, Word[64]) }")
  @preterm.new_type_abbrev("asm_label", @term_syntax.parse_type("Positive"))
  datatype(
    "asm_instruction",
    (
      #|enum Asm_instruction {
      #|  Asm_Pmv(Asm_ireg, Asm_ireg);
      #|  Asm_Pcsel(Asm_ireg, Asm_ireg, Asm_ireg, Asm_ireg);
      // 32-bit integer register-immediate instructions
      #|  Asm_Paddiw(Asm_ireg, Asm_ireg0, Word[32]);
      #|  Asm_Psltiw(Asm_ireg, Asm_ireg0, Word[32]);
      #|  Asm_Psltiuw(Asm_ireg, Asm_ireg0, Word[32]);
      #|  Asm_Pandiw(Asm_ireg, Asm_ireg0, Word[32]);
      #|  Asm_Poriw(Asm_ireg, Asm_ireg0, Word[32]);
      #|  Asm_Pxoriw(Asm_ireg, Asm_ireg0, Word[32]);
      #|  Asm_Pslliw(Asm_ireg, Asm_ireg0, Word[32]);
      #|  Asm_Psrliw(Asm_ireg, Asm_ireg0, Word[32]);
      #|  Asm_Psraiw(Asm_ireg, Asm_ireg0, Word[32]);
      #|  Asm_Pluiw(Asm_ireg, Word[32]);
      // 32-bit integer register-register instructions
      #|  Asm_Paddw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Psubw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pmulw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pmulhw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pmulhuw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pdivw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pdivuw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Premw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Premuw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Psltw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Psltuw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pseqw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Psnew(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pandw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Porw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pxorw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Psllw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Psrlw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Psraw(Asm_ireg, Asm_ireg0, Asm_ireg0);
      // 64-bit integer register-immediate instructions
      #|  Asm_Paddil(Asm_ireg, Asm_ireg0, Word[64]);
      #|  Asm_Psltil(Asm_ireg, Asm_ireg0, Word[64]);
      #|  Asm_Psltiul(Asm_ireg, Asm_ireg0, Word[64]);
      #|  Asm_Pandil(Asm_ireg, Asm_ireg0, Word[64]);
      #|  Asm_Poril(Asm_ireg, Asm_ireg0, Word[64]);
      #|  Asm_Pxoril(Asm_ireg, Asm_ireg0, Word[64]);
      #|  Asm_Psllil(Asm_ireg, Asm_ireg0, Word[32]);
      #|  Asm_Psrlil(Asm_ireg, Asm_ireg0, Word[32]);
      #|  Asm_Psrail(Asm_ireg, Asm_ireg0, Word[32]);
      #|  Asm_Pluil(Asm_ireg, Word[64]);
      // 64-bit integer register-register instructions
      #|  Asm_Paddl(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Psubl(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pmull(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pmulhl(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pmulhul(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pdivl(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pdivul(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Preml(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Premul(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Psltl(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Psltul(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pseql(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Psnel(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pandl(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Porl(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pxorl(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pslll(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Psrll(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Psral(Asm_ireg, Asm_ireg0, Asm_ireg0);
      #|  Asm_Pcvtl2w(Asm_ireg, Asm_ireg0);
      #|  Asm_Pcvtw2l(Asm_ireg);
      // Unconditional jumps.  Links are always to X1/RA.
      #|  Asm_Pj_l(Asm_label);
      #|  Asm_Pj_s(Positive, Signature);
      #|  Asm_Pj_r(Asm_ireg, Signature);
      #|  Asm_Pjal_s(Positive, Signature);
      #|  Asm_Pjal_r(Asm_ireg, Signature);
      // Conditional branches, 32-bit comparisons
      #|  Asm_Pbeqw(Asm_ireg0, Asm_ireg0, Asm_label);
      #|  Asm_Pbnew(Asm_ireg0, Asm_ireg0, Asm_label);
      #|  Asm_Pbltw(Asm_ireg0, Asm_ireg0, Asm_label);
      #|  Asm_Pbltuw(Asm_ireg0, Asm_ireg0, Asm_label);
      #|  Asm_Pbgew(Asm_ireg0, Asm_ireg0, Asm_label);
      #|  Asm_Pbgeuw(Asm_ireg0, Asm_ireg0, Asm_label);
      // Conditional branches, 64-bit comparisons
      #|  Asm_Pbeql(Asm_ireg0, Asm_ireg0, Asm_label);
      #|  Asm_Pbnel(Asm_ireg0, Asm_ireg0, Asm_label);
      #|  Asm_Pbltl(Asm_ireg0, Asm_ireg0, Asm_label);
      #|  Asm_Pbltul(Asm_ireg0, Asm_ireg0, Asm_label);
      #|  Asm_Pbgel(Asm_ireg0, Asm_ireg0, Asm_label);
      #|  Asm_Pbgeul(Asm_ireg0, Asm_ireg0, Asm_label);
      // Loads and stores
      #|  Asm_Plb(Asm_ireg, Asm_ireg, Asm_offset);
      #|  Asm_Plbu(Asm_ireg, Asm_ireg, Asm_offset);
      #|  Asm_Plh(Asm_ireg, Asm_ireg, Asm_offset);
      #|  Asm_Plhu(Asm_ireg, Asm_ireg, Asm_offset);
      #|  Asm_Plw(Asm_ireg, Asm_ireg, Asm_offset);
      #|  Asm_Plw_a(Asm_ireg, Asm_ireg, Asm_offset);
      #|  Asm_Pld(Asm_ireg, Asm_ireg, Asm_offset);
      #|  Asm_Pld_a(Asm_ireg, Asm_ireg, Asm_offset);
      #|  Asm_Psb(Asm_ireg, Asm_ireg, Asm_offset);
      #|  Asm_Psh(Asm_ireg, Asm_ireg, Asm_offset);
      #|  Asm_Psw(Asm_ireg, Asm_ireg, Asm_offset);
      #|  Asm_Psw_a(Asm_ireg, Asm_ireg, Asm_offset);
      #|  Asm_Psd(Asm_ireg, Asm_ireg, Asm_offset);
      #|  Asm_Psd_a(Asm_ireg, Asm_ireg, Asm_offset);
      // Synchronization
      #|  Asm_Pfence;
      // floating point register move
      #|  Asm_Pfmv(Asm_freg, Asm_freg);
      #|  Asm_Pfmvxs(Asm_ireg, Asm_freg);
      #|  Asm_Pfmvsx(Asm_freg, Asm_ireg);
      #|  Asm_Pfmvxd(Asm_ireg, Asm_freg);
      #|  Asm_Pfmvdx(Asm_freg, Asm_ireg);
      // 32-bit (single-precision) floating point
      #|  Asm_Pfls(Asm_freg, Asm_ireg, Asm_offset);
      #|  Asm_Pfss(Asm_freg, Asm_ireg, Asm_offset);
      #|  Asm_Pfnegs(Asm_freg, Asm_freg);
      #|  Asm_Pfabss(Asm_freg, Asm_freg);
      #|  Asm_Pfadds(Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfsubs(Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfmuls(Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfdivs(Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfmins(Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfmaxs(Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfeqs(Asm_ireg, Asm_freg, Asm_freg);
      #|  Asm_Pflts(Asm_ireg, Asm_freg, Asm_freg);
      #|  Asm_Pfles(Asm_ireg, Asm_freg, Asm_freg);
      #|  Asm_Pfsqrts(Asm_freg, Asm_freg);
      #|  Asm_Pfmadds(Asm_freg, Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfmsubs(Asm_freg, Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfnmadds(Asm_freg, Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfnmsubs(Asm_freg, Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfcvtws(Asm_ireg, Asm_freg);
      #|  Asm_Pfcvtwus(Asm_ireg, Asm_freg);
      #|  Asm_Pfcvtsw(Asm_freg, Asm_ireg0);
      #|  Asm_Pfcvtswu(Asm_freg, Asm_ireg0);
      #|  Asm_Pfcvtls(Asm_ireg, Asm_freg);
      #|  Asm_Pfcvtlus(Asm_ireg, Asm_freg);
      #|  Asm_Pfcvtsl(Asm_freg, Asm_ireg0);
      #|  Asm_Pfcvtslu(Asm_freg, Asm_ireg0);
      // 64-bit (double-precision) floating point
      #|  Asm_Pfld(Asm_freg, Asm_ireg, Asm_offset);
      #|  Asm_Pfld_a(Asm_freg, Asm_ireg, Asm_offset);
      #|  Asm_Pfsd(Asm_freg, Asm_ireg, Asm_offset);
      #|  Asm_Pfsd_a(Asm_freg, Asm_ireg, Asm_offset);
      #|  Asm_Pfnegd(Asm_freg, Asm_freg);
      #|  Asm_Pfabsd(Asm_freg, Asm_freg);
      #|  Asm_Pfaddd(Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfsubd(Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfmuld(Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfdivd(Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfmind(Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfmaxd(Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfeqd(Asm_ireg, Asm_freg, Asm_freg);
      #|  Asm_Pfltd(Asm_ireg, Asm_freg, Asm_freg);
      #|  Asm_Pfled(Asm_ireg, Asm_freg, Asm_freg);
      #|  Asm_Pfsqrtd(Asm_freg, Asm_freg);
      #|  Asm_Pfmaddd(Asm_freg, Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfmsubd(Asm_freg, Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfnmaddd(Asm_freg, Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfnmsubd(Asm_freg, Asm_freg, Asm_freg, Asm_freg);
      #|  Asm_Pfcvtwd(Asm_ireg, Asm_freg);
      #|  Asm_Pfcvtwud(Asm_ireg, Asm_freg);
      #|  Asm_Pfcvtdw(Asm_freg, Asm_ireg0);
      #|  Asm_Pfcvtdwu(Asm_freg, Asm_ireg0);
      #|  Asm_Pfcvtld(Asm_ireg, Asm_freg);
      #|  Asm_Pfcvtlud(Asm_ireg, Asm_freg);
      #|  Asm_Pfcvtdl(Asm_freg, Asm_ireg0);
      #|  Asm_Pfcvtdlu(Asm_freg, Asm_ireg0);
      #|  Asm_Pfcvtds(Asm_freg, Asm_freg);
      #|  Asm_Pfcvtsd(Asm_freg, Asm_freg);
      // Pseudo-instructions
      #|  Asm_Pallocframe(Int, Word[64]);
      #|  Asm_Pfreeframe(Int, Word[64]);
      #|  Asm_Plabel(Asm_label);
      #|  Asm_Ploadsymbol(Asm_ireg, Positive, Word[64]);
      #|  Asm_Ploadsymbol_high(Asm_ireg, Positive, Word[64]);
      #|  Asm_Ploadli(Asm_ireg, Word[64]);
      #|  Asm_Ploadfi(Asm_freg, Word[64]);
      #|  Asm_Ploadsi(Asm_freg, Word[32]);
      #|  Asm_Pbtbl(Asm_ireg, List[Asm_label]);
      #|  Asm_Pbuiltin(External_function, List[Builtin_arg[Asm_preg]], Builtin_res[Asm_preg]);
      #|  Asm_Pnop;
      #|  Asm_Pcfi_rel_offset(Word[32]);
      #|  Asm_Pcfi_adjust(Word[32])
      #|}
    ),
  )
  @preterm.new_type_abbrev("asm_code", @term_syntax.parse_type("List[Asm_instruction]"))
  datatype("asm_function", "enum Asm_function { Asm_Mkfunction(Signature, Asm_code) }")
  def("asm_fn_sig", "asm_fn_sig(Asm_Mkfunction(sg, code)) == sg")
  def("asm_fn_code", "asm_fn_code(Asm_Mkfunction(sg, code)) == code")
  @preterm.new_type_abbrev("asm_fundef", @term_syntax.parse_type("Fundef[Asm_function]"))
  @preterm.new_type_abbrev("asm_program", @term_syntax.parse_type("Program[Asm_fundef, Unit]"))
  @preterm.new_type_abbrev("asm_regset", @term_syntax.parse_type("(Asm_preg) -> Val"))
  @preterm.new_type_abbrev("asm_genv", @term_syntax.parse_type("Genv[Asm_fundef, Unit]"))
}

///|
fn define_asm_regset() -> Unit raise {
  def(
    "asm_get0w",
    (
      #|(asm_get0w : (Asm_regset, Asm_ireg0) -> Val)(rs, Asm_X0) == Vint(integers_zero) &&
      #|asm_get0w(rs, Asm_X(r)) == rs(Asm_IR(r))
    ),
  )
  def(
    "asm_get0l",
    (
      #|(asm_get0l : (Asm_regset, Asm_ireg0) -> Val)(rs, Asm_X0) == Vlong(integers_zero) &&
      #|asm_get0l(rs, Asm_X(r)) == rs(Asm_IR(r))
    ),
  )
  def(
    "asm_undef_regs",
    (
      #|(asm_undef_regs : (List[Asm_preg], Asm_regset) -> Asm_regset)(NIL, rs) == rs &&
      #|asm_undef_regs(CONS(r, rl), rs) == asm_undef_regs(rl, emap_set(r, Vundef, rs))
    ),
  )
  def(
    "asm_set_pair",
    (
      #|(asm_set_pair : (Rpair[Asm_preg], Val, Asm_regset) -> Asm_regset)(One(r), v, rs) ==
      #|  emap_set(r, v, rs) &&
      #|asm_set_pair(Twolong(hi, lo), v, rs) ==
      #|  emap_set(lo, val_loword(v), emap_set(hi, val_hiword(v), rs))
    ),
  )
  def(
    "asm_set_regs",
    (
      #|(asm_set_regs : (List[Asm_preg], List[Val], Asm_regset) -> Asm_regset)(NIL, vl, rs) == rs &&
      #|asm_set_regs(CONS(r, rl), vl, rs) == (match vl {
      #|  NIL => rs;
      #|  CONS(v, rest) => asm_set_regs(rl, rest, emap_set(r, v, rs))
      #|})
    ),
  )
  def(
    "asm_set_res",
    (
      #|(asm_set_res : (Builtin_res[Asm_preg], Val, Asm_regset) -> Asm_regset)(BR(r), v, rs) ==
      #|  emap_set(r, v, rs) &&
      #|asm_set_res(BR_none, v, rs) == rs &&
      #|asm_set_res(BR_splitlong(hi, lo), v, rs) ==
      #|  asm_set_res(lo, val_loword(v), asm_set_res(hi, val_hiword(v), rs))
    ),
  )
  def(
    "asm_find_instr",
    "∀ pos : Int, ∀ c : Asm_code, asm_find_instr(pos, c) == list_nth_z(c, pos)",
  )
  def(
    "asm_is_label",
    (
      #|∀ lbl : Asm_label, ∀ instr : Asm_instruction,
      #|asm_is_label(lbl, instr) == (match instr {
      #|  Asm_Plabel(lbl') => lbl == lbl';
      #|  other => F
      #|})
    ),
  )
  def(
    "asm_label_pos",
    (
      #|(asm_label_pos : (Asm_label, Int, Asm_code) -> Option[Int])(lbl, pos, NIL) == NONE &&
      #|asm_label_pos(lbl, pos, CONS(instr, c)) ==
      #|  (if asm_is_label(lbl, instr) { SOME(pos + int_of_num(1)) }
      #|   else { asm_label_pos(lbl, pos + int_of_num(1), c) })
    ),
  )
}

// CompCert's riscV/Asm.v (v3.18), symbolic addresses and instruction
// execution. HOL equality implements Val.eq. The existing val_* definitions
// supply the float and single operations. Builtins are Stuck here and take
// their own step rule. The other Stuck cases are the same as in Coq.
// The full match and the single recursor definition both overflowed the
// wasm-gc stack. The exec_instr cases are grouped by instruction family.
// The first six groups return NONE outside their family. The final group
// handles pseudo-instructions and the Stuck cases.

///|
fn define_asm_symbol_halves() -> Unit raise {
  let address = "(Asm_genv, Positive, Word[64])"
  let pair = "(\{address} -> Word[64], \{address} -> Val)"
  let law =
    "∀ ge : Asm_genv, ∀ id : Positive, ∀ ofs : Word[64], " +
    "val_offset_ptr(SND(halves)(ge, id, ofs), FST(halves)(ge, id, ofs)) == genv_symbol_address(ge, id, ofs)"
  def("asm_symbol_halves_wf", "∀ halves : \{pair}, asm_symbol_halves_wf(halves) == (\{law})")
  let exists = @tactics.prove(
    @common.tm("∃ halves : \{pair}, asm_symbol_halves_wf(halves)"),
    seq([
      @tactics.exists_tac(@common.tm(
        "((ge : Asm_genv) => (id : Positive) => (ofs : Word[64]) => (integers_zero : Word[64]), " +
        "(genv_symbol_address : \{address} -> Val))",
      )),
      rw([thm("asm_symbol_halves_wf"), @pair.thm("FST"), @pair.thm("SND"), thm("genv_symbol_address")]),
      @tactics.x_gen_tac(@common.tm("(ge : Asm_genv)")),
      @tactics.x_gen_tac(@common.tm("(id : Positive)")),
      @tactics.gen_tac,
      @tactics.struct_cases_tac(@bool.ispec(
        @common.tm("genv_find_symbol((ge : Asm_genv), (id : Positive))"),
        @ind_types.cases("option"),
      )),
      rw([
        thm("val_offset_ptr"), thm("integers_add"), thm("integers_zero"),
        thm("integers_repr"), thm("integers_unsigned"), @equal.gsym(@words.thm("WORD_IWORD")),
        @words.thm("VAL_WORD_0"), @int.thm("INT_ADD_RID"), @words.thm("WORD_VAL"),
      ]),
    ]),
  )
  record(
    "asm_symbol_halves_tybij",
    @class.new_type_definition("asm_symbol_halves", ("mk_asm_symbol_halves", "dest_asm_symbol_halves"), exists),
    "datatype",
  )
  @kernel.new_constant("asm_linker_halves", @term_syntax.parse_type("Asm_symbol_halves"))
  def(
    "asm_low_half",
    "∀ ge : Asm_genv, ∀ id : Positive, ∀ ofs : Word[64], " +
    "asm_low_half(ge, id, ofs) == FST(dest_asm_symbol_halves(asm_linker_halves))(ge, id, ofs)",
  )
  def(
    "asm_high_half",
    "∀ ge : Asm_genv, ∀ id : Positive, ∀ ofs : Word[64], " +
    "asm_high_half(ge, id, ofs) == SND(dest_asm_symbol_halves(asm_linker_halves))(ge, id, ofs)",
  )
}

///|
fn prove_asm_symbol_halves() -> Unit raise {
  lemma(
    "asm_low_high_half",
    (
      #|∀ ge : Asm_genv, ∀ id : Positive, ∀ ofs : Word[64],
      #|val_offset_ptr(asm_high_half(ge, id, ofs), asm_low_half(ge, id, ofs)) ==
      #|  genv_symbol_address(ge, id, ofs)
    ),
    g => {
      let (abs_rep, rep_abs) = @bool.conj_pair(thm("asm_symbol_halves_tybij"))
      let rep = @common.tm("dest_asm_symbol_halves(asm_linker_halves)")
      let wf = @bool.spec(rep, rep_abs)
      let round_trip = @equal.ap_term(
        @common.tm("dest_asm_symbol_halves"),
        @bool.spec(@common.tm("asm_linker_halves"), abs_rep),
      )
      let holds = @kernel.eq_mp(@equal.sym(wf), round_trip)
      seq([
        rw([thm("asm_low_half"), thm("asm_high_half")]),
        @tactics.accept_tac(@simp.rewrite_rule(@list.List([thm("asm_symbol_halves_wf")]))(holds)),
      ])(g)
    },
  )
}

///|
fn define_asm_exec() -> Unit raise {
  datatype("asm_outcome", "enum Asm_outcome { Asm_Next(Asm_regset, Mem); Asm_Stuck }")
  def(
    "asm_nextinstr",
    (
      #|∀ rs : Asm_regset, asm_nextinstr(rs) ==
      #|  emap_set(Asm_PC, val_offset_ptr(rs(Asm_PC), integers_one), rs)
    ),
  )
  def(
    "asm_goto_label",
    (
      #|∀ f : Asm_function, ∀ lbl : Asm_label, ∀ rs : Asm_regset, ∀ m : Mem,
      #|asm_goto_label(f, lbl, rs, m) == (match asm_label_pos(lbl, int_of_num(0), asm_fn_code(f)) {
      #|  NONE => Asm_Stuck;
      #|  SOME(pos) => (match rs(Asm_PC) {
      #|    Vptr(b, ofs) => Asm_Next(emap_set(Asm_PC, Vptr(b, integers_repr(pos)), rs), m);
      #|    other => Asm_Stuck
      #|  })
      #|})
    ),
  )
  def(
    "asm_eval_offset",
    (
      #|(asm_eval_offset : (Asm_genv, Asm_offset) -> Word[64])(ge, Asm_Ofsimm(n)) == n &&
      #|asm_eval_offset(ge, Asm_Ofslow(id, delta)) == asm_low_half(ge, id, delta)
    ),
  )
  def(
    "asm_exec_load",
    (
      #|∀ ge : Asm_genv, ∀ chunk : Memory_chunk, ∀ rs : Asm_regset, ∀ m : Mem,
      #|∀ d : Asm_preg, ∀ a : Asm_ireg, ∀ ofs : Asm_offset,
      #|asm_exec_load(ge, chunk, rs, m, d, a, ofs) ==
      #|  (match mem_loadv(chunk, m, val_offset_ptr(rs(Asm_IR(a)), asm_eval_offset(ge, ofs))) {
      #|    NONE => Asm_Stuck;
      #|    SOME(v) => Asm_Next(asm_nextinstr(emap_set(d, v, rs)), m)
      #|  })
    ),
  )
  def(
    "asm_exec_store",
    (
      #|∀ ge : Asm_genv, ∀ chunk : Memory_chunk, ∀ rs : Asm_regset, ∀ m : Mem,
      #|∀ s : Asm_preg, ∀ a : Asm_ireg, ∀ ofs : Asm_offset,
      #|asm_exec_store(ge, chunk, rs, m, s, a, ofs) ==
      #|  (match mem_storev(chunk, m, val_offset_ptr(rs(Asm_IR(a)), asm_eval_offset(ge, ofs)), rs(s)) {
      #|    NONE => Asm_Stuck;
      #|    SOME(m') => Asm_Next(asm_nextinstr(rs), m')
      #|  })
    ),
  )
  def(
    "asm_eval_branch",
    (
      #|∀ f : Asm_function, ∀ l : Asm_label, ∀ rs : Asm_regset, ∀ m : Mem, ∀ res : Option[Bool],
      #|asm_eval_branch(f, l, rs, m, res) == (match res {
      #|  SOME(taken) => if taken { asm_goto_label(f, l, rs, m) } else { Asm_Next(asm_nextinstr(rs), m) };
      #|  NONE => Asm_Stuck
      #|})
    ),
  )
}

///|
fn define_asm_exec_instr() -> Unit raise {
  def(
    "asm_exec_word",
    (
      #|∀ i : Asm_instruction, ∀ rs : Asm_regset, ∀ m : Mem,
      #|asm_exec_word(i, rs, m) == (match i {
      #|  Asm_Pmv(d, s) => SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), rs(Asm_IR(s)), rs)), m));
      #|  Asm_Pcsel(d, c, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(Asm_X31), Vundef,
      #|      emap_set(Asm_IR(d), (if rs(Asm_IR(c)) == vone { rs(Asm_IR(s1)) }
      #|                         else { if rs(Asm_IR(c)) == vzero { rs(Asm_IR(s2)) } else { Vundef } }), rs))), m));
      // 32-bit integer register-immediate
      #|  Asm_Paddiw(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_add(asm_get0w(rs, s), Vint(i)), rs)), m));
      #|  Asm_Psltiw(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_cmp(Clt, asm_get0w(rs, s), Vint(i)), rs)), m));
      #|  Asm_Psltiuw(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_cmpu(mem_valid_pointer(m), Clt, asm_get0w(rs, s), Vint(i)), rs)), m));
      #|  Asm_Pandiw(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_and(asm_get0w(rs, s), Vint(i)), rs)), m));
      #|  Asm_Poriw(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_or(asm_get0w(rs, s), Vint(i)), rs)), m));
      #|  Asm_Pxoriw(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_xor(asm_get0w(rs, s), Vint(i)), rs)), m));
      #|  Asm_Pslliw(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_shl(asm_get0w(rs, s), Vint(i)), rs)), m));
      #|  Asm_Psrliw(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_shru(asm_get0w(rs, s), Vint(i)), rs)), m));
      #|  Asm_Psraiw(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_shr(asm_get0w(rs, s), Vint(i)), rs)), m));
      #|  Asm_Pluiw(d, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), Vint(integers_shl(i, integers_repr(int_of_num(12)))), rs)), m));
      // 32-bit integer register-register
      #|  Asm_Paddw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_add(asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Psubw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_sub(asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Pmulw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_mul(asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Pmulhw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_mulhs(asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Pmulhuw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_mulhu(asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Pdivw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_divs(asm_get0w(rs, s1), asm_get0w(rs, s2))), rs)), m));
      #|  Asm_Pdivuw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_divu(asm_get0w(rs, s1), asm_get0w(rs, s2))), rs)), m));
      #|  Asm_Premw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_mods(asm_get0w(rs, s1), asm_get0w(rs, s2))), rs)), m));
      #|  Asm_Premuw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_modu(asm_get0w(rs, s1), asm_get0w(rs, s2))), rs)), m));
      #|  Asm_Psltw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_cmp(Clt, asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Psltuw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_cmpu(mem_valid_pointer(m), Clt, asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Pseqw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_cmpu(mem_valid_pointer(m), Ceq, asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Psnew(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_cmpu(mem_valid_pointer(m), Cne, asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Pandw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_and(asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Porw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_or(asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Pxorw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_xor(asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Psllw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_shl(asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Psrlw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_shru(asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  Asm_Psraw(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_shr(asm_get0w(rs, s1), asm_get0w(rs, s2)), rs)), m));
      #|  other => NONE
      #|})
    ),
  )
  def(
    "asm_exec_long",
    (
      #|∀ i : Asm_instruction, ∀ rs : Asm_regset, ∀ m : Mem,
      #|asm_exec_long(i, rs, m) == (match i {
      #|  Asm_Paddil(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_addl(asm_get0l(rs, s), Vlong(i)), rs)), m));
      #|  Asm_Psltil(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_cmpl(Clt, asm_get0l(rs, s), Vlong(i))), rs)), m));
      #|  Asm_Psltiul(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_cmplu(mem_valid_pointer(m), Clt, asm_get0l(rs, s), Vlong(i))), rs)), m));
      #|  Asm_Pandil(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_andl(asm_get0l(rs, s), Vlong(i)), rs)), m));
      #|  Asm_Poril(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_orl(asm_get0l(rs, s), Vlong(i)), rs)), m));
      #|  Asm_Pxoril(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_xorl(asm_get0l(rs, s), Vlong(i)), rs)), m));
      #|  Asm_Psllil(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_shll(asm_get0l(rs, s), Vint(i)), rs)), m));
      #|  Asm_Psrlil(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_shrlu(asm_get0l(rs, s), Vint(i)), rs)), m));
      #|  Asm_Psrail(d, s, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_shrl(asm_get0l(rs, s), Vint(i)), rs)), m));
      #|  Asm_Pluil(d, i) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), Vlong(integers_sign_ext(int_of_num(32), integers_shl(i, integers_repr(int_of_num(12))))), rs)), m));
      // 64-bit integer register-register
      #|  Asm_Paddl(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_addl(asm_get0l(rs, s1), asm_get0l(rs, s2)), rs)), m));
      #|  Asm_Psubl(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_subl(asm_get0l(rs, s1), asm_get0l(rs, s2)), rs)), m));
      #|  Asm_Pmull(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_mull(asm_get0l(rs, s1), asm_get0l(rs, s2)), rs)), m));
      #|  Asm_Pmulhl(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_mullhs(asm_get0l(rs, s1), asm_get0l(rs, s2)), rs)), m));
      #|  Asm_Pmulhul(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_mullhu(asm_get0l(rs, s1), asm_get0l(rs, s2)), rs)), m));
      #|  Asm_Pdivl(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_divls(asm_get0l(rs, s1), asm_get0l(rs, s2))), rs)), m));
      #|  Asm_Pdivul(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_divlu(asm_get0l(rs, s1), asm_get0l(rs, s2))), rs)), m));
      #|  Asm_Preml(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_modls(asm_get0l(rs, s1), asm_get0l(rs, s2))), rs)), m));
      #|  Asm_Premul(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_modlu(asm_get0l(rs, s1), asm_get0l(rs, s2))), rs)), m));
      #|  Asm_Psltl(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_cmpl(Clt, asm_get0l(rs, s1), asm_get0l(rs, s2))), rs)), m));
      #|  Asm_Psltul(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_cmplu(mem_valid_pointer(m), Clt, asm_get0l(rs, s1), asm_get0l(rs, s2))), rs)), m));
      #|  Asm_Pseql(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_cmplu(mem_valid_pointer(m), Ceq, asm_get0l(rs, s1), asm_get0l(rs, s2))), rs)), m));
      #|  Asm_Psnel(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_cmplu(mem_valid_pointer(m), Cne, asm_get0l(rs, s1), asm_get0l(rs, s2))), rs)), m));
      #|  Asm_Pandl(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_andl(asm_get0l(rs, s1), asm_get0l(rs, s2)), rs)), m));
      #|  Asm_Porl(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_orl(asm_get0l(rs, s1), asm_get0l(rs, s2)), rs)), m));
      #|  Asm_Pxorl(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_xorl(asm_get0l(rs, s1), asm_get0l(rs, s2)), rs)), m));
      #|  Asm_Pslll(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_shll(asm_get0l(rs, s1), asm_get0l(rs, s2)), rs)), m));
      #|  Asm_Psrll(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_shrlu(asm_get0l(rs, s1), asm_get0l(rs, s2)), rs)), m));
      #|  Asm_Psral(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_shrl(asm_get0l(rs, s1), asm_get0l(rs, s2)), rs)), m));
      #|  Asm_Pcvtl2w(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_loword(asm_get0w(rs, s)), rs)), m));
      #|  Asm_Pcvtw2l(r) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(r), val_longofint(rs(Asm_IR(r))), rs)), m));
      #|  other => NONE
      #|})
    ),
  )
  def(
    "asm_exec_jump",
    (
      #|∀ ge : Asm_genv, ∀ f : Asm_function, ∀ i : Asm_instruction, ∀ rs : Asm_regset, ∀ m : Mem,
      #|asm_exec_jump(ge, f, i, rs, m) == (match i {
      #|  Asm_Pj_l(l) => SOME(asm_goto_label(f, l, rs, m));
      #|  Asm_Pj_s(s, sg) =>
      #|    SOME(Asm_Next(emap_set(Asm_IR(Asm_X31), Vundef, emap_set(Asm_PC, genv_symbol_address(ge, s, integers_zero), rs)), m));
      #|  Asm_Pj_r(r, sg) => SOME(Asm_Next(emap_set(Asm_PC, rs(Asm_IR(r)), rs), m));
      #|  Asm_Pjal_s(s, sg) =>
      #|    SOME(Asm_Next(emap_set(Asm_IR(Asm_X1), val_offset_ptr(rs(Asm_PC), integers_one), emap_set(Asm_PC, genv_symbol_address(ge, s, integers_zero), rs)), m));
      #|  Asm_Pjal_r(r, sg) =>
      #|    SOME(Asm_Next(emap_set(Asm_IR(Asm_X1), val_offset_ptr(rs(Asm_PC), integers_one), emap_set(Asm_PC, rs(Asm_IR(r)), rs)), m));
      // 32-bit conditional branches
      #|  Asm_Pbeqw(s1, s2, l) =>
      #|    SOME(asm_eval_branch(f, l, rs, m, val_cmpu_bool(mem_valid_pointer(m), Ceq, asm_get0w(rs, s1), asm_get0w(rs, s2))));
      #|  Asm_Pbnew(s1, s2, l) =>
      #|    SOME(asm_eval_branch(f, l, rs, m, val_cmpu_bool(mem_valid_pointer(m), Cne, asm_get0w(rs, s1), asm_get0w(rs, s2))));
      #|  Asm_Pbltw(s1, s2, l) =>
      #|    SOME(asm_eval_branch(f, l, rs, m, val_cmp_bool(Clt, asm_get0w(rs, s1), asm_get0w(rs, s2))));
      #|  Asm_Pbltuw(s1, s2, l) =>
      #|    SOME(asm_eval_branch(f, l, rs, m, val_cmpu_bool(mem_valid_pointer(m), Clt, asm_get0w(rs, s1), asm_get0w(rs, s2))));
      #|  Asm_Pbgew(s1, s2, l) =>
      #|    SOME(asm_eval_branch(f, l, rs, m, val_cmp_bool(Cge, asm_get0w(rs, s1), asm_get0w(rs, s2))));
      #|  Asm_Pbgeuw(s1, s2, l) =>
      #|    SOME(asm_eval_branch(f, l, rs, m, val_cmpu_bool(mem_valid_pointer(m), Cge, asm_get0w(rs, s1), asm_get0w(rs, s2))));
      // 64-bit conditional branches
      #|  Asm_Pbeql(s1, s2, l) =>
      #|    SOME(asm_eval_branch(f, l, rs, m, val_cmplu_bool(mem_valid_pointer(m), Ceq, asm_get0l(rs, s1), asm_get0l(rs, s2))));
      #|  Asm_Pbnel(s1, s2, l) =>
      #|    SOME(asm_eval_branch(f, l, rs, m, val_cmplu_bool(mem_valid_pointer(m), Cne, asm_get0l(rs, s1), asm_get0l(rs, s2))));
      #|  Asm_Pbltl(s1, s2, l) =>
      #|    SOME(asm_eval_branch(f, l, rs, m, val_cmpl_bool(Clt, asm_get0l(rs, s1), asm_get0l(rs, s2))));
      #|  Asm_Pbltul(s1, s2, l) =>
      #|    SOME(asm_eval_branch(f, l, rs, m, val_cmplu_bool(mem_valid_pointer(m), Clt, asm_get0l(rs, s1), asm_get0l(rs, s2))));
      #|  Asm_Pbgel(s1, s2, l) =>
      #|    SOME(asm_eval_branch(f, l, rs, m, val_cmpl_bool(Cge, asm_get0l(rs, s1), asm_get0l(rs, s2))));
      #|  Asm_Pbgeul(s1, s2, l) =>
      #|    SOME(asm_eval_branch(f, l, rs, m, val_cmplu_bool(mem_valid_pointer(m), Cge, asm_get0l(rs, s1), asm_get0l(rs, s2))));
      #|  other => NONE
      #|})
    ),
  )
  def(
    "asm_exec_memory",
    (
      #|∀ ge : Asm_genv, ∀ i : Asm_instruction, ∀ rs : Asm_regset, ∀ m : Mem,
      #|asm_exec_memory(ge, i, rs, m) == (match i {
      #|  Asm_Plb(d, a, ofs) => SOME(asm_exec_load(ge, Mint8signed, rs, m, Asm_IR(d), a, ofs));
      #|  Asm_Plbu(d, a, ofs) => SOME(asm_exec_load(ge, Mint8unsigned, rs, m, Asm_IR(d), a, ofs));
      #|  Asm_Plh(d, a, ofs) => SOME(asm_exec_load(ge, Mint16signed, rs, m, Asm_IR(d), a, ofs));
      #|  Asm_Plhu(d, a, ofs) => SOME(asm_exec_load(ge, Mint16unsigned, rs, m, Asm_IR(d), a, ofs));
      #|  Asm_Plw(d, a, ofs) => SOME(asm_exec_load(ge, Mint32, rs, m, Asm_IR(d), a, ofs));
      #|  Asm_Plw_a(d, a, ofs) => SOME(asm_exec_load(ge, Many32, rs, m, Asm_IR(d), a, ofs));
      #|  Asm_Pld(d, a, ofs) => SOME(asm_exec_load(ge, Mint64, rs, m, Asm_IR(d), a, ofs));
      #|  Asm_Pld_a(d, a, ofs) => SOME(asm_exec_load(ge, Many64, rs, m, Asm_IR(d), a, ofs));
      #|  Asm_Psb(s, a, ofs) => SOME(asm_exec_store(ge, Mint8unsigned, rs, m, Asm_IR(s), a, ofs));
      #|  Asm_Psh(s, a, ofs) => SOME(asm_exec_store(ge, Mint16unsigned, rs, m, Asm_IR(s), a, ofs));
      #|  Asm_Psw(s, a, ofs) => SOME(asm_exec_store(ge, Mint32, rs, m, Asm_IR(s), a, ofs));
      #|  Asm_Psw_a(s, a, ofs) => SOME(asm_exec_store(ge, Many32, rs, m, Asm_IR(s), a, ofs));
      #|  Asm_Psd(s, a, ofs) => SOME(asm_exec_store(ge, Mint64, rs, m, Asm_IR(s), a, ofs));
      #|  Asm_Psd_a(s, a, ofs) => SOME(asm_exec_store(ge, Many64, rs, m, Asm_IR(s), a, ofs));
      #|  other => NONE
      #|})
    ),
  )
  def(
    "asm_exec_single",
    (
      #|∀ ge : Asm_genv, ∀ i : Asm_instruction, ∀ rs : Asm_regset, ∀ m : Mem,
      #|asm_exec_single(ge, i, rs, m) == (match i {
      #|  Asm_Pfmv(d, s) => SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), rs(Asm_FR(s)), rs)), m));
      // Single precision
      #|  Asm_Pfls(d, a, ofs) => SOME(asm_exec_load(ge, Mfloat32, rs, m, Asm_FR(d), a, ofs));
      #|  Asm_Pfss(s, a, ofs) => SOME(asm_exec_store(ge, Mfloat32, rs, m, Asm_FR(s), a, ofs));
      #|  Asm_Pfnegs(d, s) => SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_negfs(rs(Asm_FR(s))), rs)), m));
      #|  Asm_Pfabss(d, s) => SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_absfs(rs(Asm_FR(s))), rs)), m));
      #|  Asm_Pfadds(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_addfs(rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pfsubs(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_subfs(rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pfmuls(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_mulfs(rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pfdivs(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_divfs(rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pfeqs(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_cmpfs(Ceq, rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pflts(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_cmpfs(Clt, rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pfles(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_cmpfs(Cle, rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pfcvtws(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_intofsingle(rs(Asm_FR(s)))), rs)), m));
      #|  Asm_Pfcvtwus(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_intuofsingle(rs(Asm_FR(s)))), rs)), m));
      #|  Asm_Pfcvtsw(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_maketotal(val_singleofint(asm_get0w(rs, s))), rs)), m));
      #|  Asm_Pfcvtswu(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_maketotal(val_singleofintu(asm_get0w(rs, s))), rs)), m));
      #|  Asm_Pfcvtls(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_longofsingle(rs(Asm_FR(s)))), rs)), m));
      #|  Asm_Pfcvtlus(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_longuofsingle(rs(Asm_FR(s)))), rs)), m));
      #|  Asm_Pfcvtsl(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_maketotal(val_singleoflong(asm_get0l(rs, s))), rs)), m));
      #|  Asm_Pfcvtslu(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_maketotal(val_singleoflongu(asm_get0l(rs, s))), rs)), m));
      #|  other => NONE
      #|})
    ),
  )
  def(
    "asm_exec_double",
    (
      #|∀ ge : Asm_genv, ∀ i : Asm_instruction, ∀ rs : Asm_regset, ∀ m : Mem,
      #|asm_exec_double(ge, i, rs, m) == (match i {
      #|  Asm_Pfld(d, a, ofs) => SOME(asm_exec_load(ge, Mfloat64, rs, m, Asm_FR(d), a, ofs));
      #|  Asm_Pfld_a(d, a, ofs) => SOME(asm_exec_load(ge, Many64, rs, m, Asm_FR(d), a, ofs));
      #|  Asm_Pfsd(s, a, ofs) => SOME(asm_exec_store(ge, Mfloat64, rs, m, Asm_FR(s), a, ofs));
      #|  Asm_Pfsd_a(s, a, ofs) => SOME(asm_exec_store(ge, Many64, rs, m, Asm_FR(s), a, ofs));
      #|  Asm_Pfnegd(d, s) => SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_negf(rs(Asm_FR(s))), rs)), m));
      #|  Asm_Pfabsd(d, s) => SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_absf(rs(Asm_FR(s))), rs)), m));
      #|  Asm_Pfaddd(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_addf(rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pfsubd(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_subf(rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pfmuld(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_mulf(rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pfdivd(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_divf(rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pfeqd(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_cmpf(Ceq, rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pfltd(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_cmpf(Clt, rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pfled(d, s1, s2) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_cmpf(Cle, rs(Asm_FR(s1)), rs(Asm_FR(s2))), rs)), m));
      #|  Asm_Pfcvtwd(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_intoffloat(rs(Asm_FR(s)))), rs)), m));
      #|  Asm_Pfcvtwud(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_intuoffloat(rs(Asm_FR(s)))), rs)), m));
      #|  Asm_Pfcvtdw(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_maketotal(val_floatofint(asm_get0w(rs, s))), rs)), m));
      #|  Asm_Pfcvtdwu(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_maketotal(val_floatofintu(asm_get0w(rs, s))), rs)), m));
      #|  Asm_Pfcvtld(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_longoffloat(rs(Asm_FR(s)))), rs)), m));
      #|  Asm_Pfcvtlud(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_IR(d), val_maketotal(val_longuoffloat(rs(Asm_FR(s)))), rs)), m));
      #|  Asm_Pfcvtdl(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_maketotal(val_floatoflong(asm_get0l(rs, s))), rs)), m));
      #|  Asm_Pfcvtdlu(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_maketotal(val_floatoflongu(asm_get0l(rs, s))), rs)), m));
      #|  Asm_Pfcvtds(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_floatofsingle(rs(Asm_FR(s))), rs)), m));
      #|  Asm_Pfcvtsd(d, s) =>
      #|    SOME(Asm_Next(asm_nextinstr(emap_set(Asm_FR(d), val_singleoffloat(rs(Asm_FR(s))), rs)), m));
      #|  other => NONE
      #|})
    ),
  )
  def(
    "asm_exec_pseudo",
    (
      #|∀ ge : Asm_genv, ∀ f : Asm_function, ∀ i : Asm_instruction, ∀ rs : Asm_regset, ∀ m : Mem,
      #|asm_exec_pseudo(ge, f, i, rs, m) == (match i {
      #|  Asm_Pallocframe(sz, pos) =>
      #|    (((allocated : (Mem, Positive)) =>
      #|      ((sp : Val) =>
      #|        match mem_storev(mptr, FST(allocated), val_offset_ptr(sp, pos), rs(Asm_IR(Asm_X2))) {
      #|          NONE => Asm_Stuck;
      #|          SOME(m2) => Asm_Next(asm_nextinstr(emap_set(Asm_IR(Asm_X31), Vundef,
      #|            emap_set(Asm_IR(Asm_X2), sp, emap_set(Asm_IR(Asm_X30), rs(Asm_IR(Asm_X2)), rs)))), m2)
      #|        })(Vptr(SND(allocated), integers_zero)))(mem_alloc(m, int_of_num(0), sz)));
      #|  Asm_Pfreeframe(sz, pos) =>
      #|    match mem_loadv(mptr, m, val_offset_ptr(rs(Asm_IR(Asm_X2)), pos)) {
      #|      NONE => Asm_Stuck;
      #|      SOME(v) => (match rs(Asm_IR(Asm_X2)) {
      #|        Vptr(stk, ofs) => (match mem_free(m, stk, int_of_num(0), sz) {
      #|          NONE => Asm_Stuck;
      #|          SOME(m2) => Asm_Next(asm_nextinstr(emap_set(Asm_IR(Asm_X31), Vundef, emap_set(Asm_IR(Asm_X2), v, rs))), m2)
      #|        });
      #|        other => Asm_Stuck
      #|      })
      #|    };
      #|  Asm_Plabel(lbl) => Asm_Next(asm_nextinstr(rs), m);
      #|  Asm_Ploadsymbol(rd, s, ofs) =>
      #|    Asm_Next(asm_nextinstr(emap_set(Asm_IR(rd), genv_symbol_address(ge, s, ofs), rs)), m);
      #|  Asm_Ploadsymbol_high(rd, s, ofs) =>
      #|    Asm_Next(asm_nextinstr(emap_set(Asm_IR(rd), asm_high_half(ge, s, ofs), rs)), m);
      #|  Asm_Ploadli(rd, i) =>
      #|    Asm_Next(asm_nextinstr(emap_set(Asm_IR(rd), Vlong(i), emap_set(Asm_IR(Asm_X31), Vundef, rs))), m);
      #|  Asm_Ploadfi(rd, f) =>
      #|    Asm_Next(asm_nextinstr(emap_set(Asm_FR(rd), Vfloat(f), emap_set(Asm_IR(Asm_X31), Vundef, rs))), m);
      #|  Asm_Ploadsi(rd, f) =>
      #|    Asm_Next(asm_nextinstr(emap_set(Asm_FR(rd), Vsingle(f), emap_set(Asm_IR(Asm_X31), Vundef, rs))), m);
      #|  Asm_Pbtbl(r, tbl) =>
      #|    match rs(Asm_IR(r)) {
      #|      Vint(n) => (match list_nth_z(tbl, integers_unsigned(n)) {
      #|        NONE => Asm_Stuck;
      #|        SOME(lbl) => asm_goto_label(f, lbl, emap_set(Asm_IR(Asm_X31), Vundef, emap_set(Asm_IR(Asm_X6), Vundef, rs)), m)
      #|      });
      #|      other => Asm_Stuck
      #|    };
      #|  Asm_Pcfi_rel_offset(ofs) => Asm_Next(asm_nextinstr(rs), m);
      #|  Asm_Pbuiltin(ef, args, res) => Asm_Stuck;
      // Instructions and directives Asmgen does not emit
      #|  Asm_Pcfi_adjust(ofs) => Asm_Stuck;
      #|  Asm_Pfence => Asm_Stuck;
      #|  Asm_Pfmvxs(d, s) => Asm_Stuck;
      #|  Asm_Pfmvsx(d, s) => Asm_Stuck;
      #|  Asm_Pfmvxd(d, s) => Asm_Stuck;
      #|  Asm_Pfmvdx(d, s) => Asm_Stuck;
      #|  Asm_Pfmins(d, s1, s2) => Asm_Stuck;
      #|  Asm_Pfmaxs(d, s1, s2) => Asm_Stuck;
      #|  Asm_Pfsqrts(d, s) => Asm_Stuck;
      #|  Asm_Pfmadds(d, s1, s2, s3) => Asm_Stuck;
      #|  Asm_Pfmsubs(d, s1, s2, s3) => Asm_Stuck;
      #|  Asm_Pfnmadds(d, s1, s2, s3) => Asm_Stuck;
      #|  Asm_Pfnmsubs(d, s1, s2, s3) => Asm_Stuck;
      #|  Asm_Pfmind(d, s1, s2) => Asm_Stuck;
      #|  Asm_Pfmaxd(d, s1, s2) => Asm_Stuck;
      #|  Asm_Pfsqrtd(d, s) => Asm_Stuck;
      #|  Asm_Pfmaddd(d, s1, s2, s3) => Asm_Stuck;
      #|  Asm_Pfmsubd(d, s1, s2, s3) => Asm_Stuck;
      #|  Asm_Pfnmaddd(d, s1, s2, s3) => Asm_Stuck;
      #|  Asm_Pfnmsubd(d, s1, s2, s3) => Asm_Stuck;
      #|  Asm_Pnop => Asm_Stuck;
      #|  other => Asm_Stuck
      #|})
    ),
  )
  def(
    "asm_exec_instr",
    (
      #|∀ ge : Asm_genv, ∀ f : Asm_function, ∀ i : Asm_instruction, ∀ rs : Asm_regset, ∀ m : Mem,
      #|asm_exec_instr(ge, f, i, rs, m) ==
      #|  (match asm_exec_word(i, rs, m) {
      #|    SOME(result) => result;
      #|    NONE =>
      #|    (match asm_exec_long(i, rs, m) {
      #|      SOME(result) => result;
      #|      NONE =>
      #|      (match asm_exec_jump(ge, f, i, rs, m) {
      #|        SOME(result) => result;
      #|        NONE =>
      #|        (match asm_exec_memory(ge, i, rs, m) {
      #|          SOME(result) => result;
      #|          NONE =>
      #|          (match asm_exec_single(ge, i, rs, m) {
      #|            SOME(result) => result;
      #|            NONE =>
      #|            (match asm_exec_double(ge, i, rs, m) {
      #|              SOME(result) => result;
      #|              NONE =>
      #|              asm_exec_pseudo(ge, f, i, rs, m)
      #|            })
      #|          })
      #|        })
      #|      })
      #|    })
      #|  })
    ),
  )
}

// CompCert v3.18, backend/Asmgenproof0.v, by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.

///|
fn prove_asmgen_pregs() -> Unit raise {
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let preg = thm("asm_preg_of")
  let data = thm("asm_data_preg")
  for (name, ty, cls) in [("ireg_of", "Asm_ireg", "Asm_IR"), ("freg_of", "Asm_freg", "Asm_FR")] {
    lemma("asmgen_" + name + "_eq", (
      $|∀ r : Mreg, ∀ r' : \{ty}, asmgen_\{name}(r) == OK(r') → asm_preg_of(r) == \{cls}(r')
    ), seq([
      gens, rw([thm("asmgen_" + name)]), cases_on("asm_preg_of(r)", "Asm_preg", "asm_preg"),
      rw([@ind_types.distinctness("res"), @equal.gsym(@ind_types.distinctness("res")),
        @ind_types.injectivity("res")]), op_meson([]),
    ]))
  }
  // A left inverse avoids a quadratic case split on two Mach registers.
  // X1 through X4, X31 and PC have no Mach counterpart.
  let integers = Array::makei(26, i => "Asm_X\{i + 5} => SOME(R\{i + 5})")
  let floats = Array::makei(32, i => "Asm_F\{i} => SOME(F\{i})")
  def("asmgen_mreg_of", (
    #|∀ p : Asm_preg, asmgen_mreg_of(p) == (match p {
    $|  Asm_IR(r) => match r { \{integers.join("; ")}; other => NONE };
    $|  Asm_FR(r) => match r { \{floats.join("; ")} };
    #|  Asm_PC => NONE
    #|})
  ))
  let cases = seq([@tactics.match_mp_tac(thm("mreg_induct")), @tactics.repeat_tac(@tactics.conj_tac)])
  lemma("asmgen_mreg_of_preg_of", "∀ r : Mreg, asmgen_mreg_of(asm_preg_of(r)) == SOME(r)",
    seq([cases, rw([preg, thm("asmgen_mreg_of")])]))
  let left = thm("asmgen_mreg_of_preg_of")
  lemma("asmgen_preg_of_injective", "∀ r1 : Mreg, ∀ r2 : Mreg, asm_preg_of(r1) == asm_preg_of(r2) → r1 == r2",
    seq([gens, @tactics.disch_then(eq => @tactics.accept_tac(
      @simp.rewrite_rule(@list.List([left, @ind_types.injectivity("option")]))(
        @equal.ap_term(@common.tm("asmgen_mreg_of"), eq)))),
    ]))
  let iregs = @ind_types.distinctness("asm_ireg")
  lemma("asmgen_preg_of_data", "∀ r : Mreg, asm_data_preg(asm_preg_of(r))",
    seq([cases, rw([preg, data, iregs, @equal.gsym(iregs)])]))
  let r = "∀ r : Asm_preg, "
  lemma("asmgen_data_diff", r + "∀ r' : Asm_preg, asm_data_preg(r) → !asm_data_preg(r') → !(r == r')",
    op_meson([]))
  for (name, target) in [("SP", "Asm_IR(Asm_X2)"), ("PC", "Asm_PC"), ("RA", "Asm_IR(Asm_X1)")] {
    let none = @tactics.prove(@common.tm("asmgen_mreg_of(\{target}) == NONE"), rw([thm("asmgen_mreg_of")]))
    lemma("asmgen_preg_of_not_" + name, "∀ r : Mreg, !(asm_preg_of(r) == \{target})", seq([
      gen, @tactics.disch_then(eq => seq([
        @tactics.mp_tac(@equal.ap_term(@common.tm("asmgen_mreg_of"), eq)),
        rw([left, none, @equal.gsym(@ind_types.distinctness("option"))]),
      ])),
    ]))
  }
  let rs = "∀ rs : Asm_regset, "
  let pc = "val_offset_ptr(rs(Asm_PC), integers_one)"
  let next = thm("asm_nextinstr")
  let gso = thm("emap_gso")
  lemma("asmgen_nextinstr_pc", rs + "asm_nextinstr(rs, Asm_PC) == \{pc}", rw([next, thm("emap_gss")]))
  lemma("asmgen_nextinstr_inv", r + rs + "!(r == Asm_PC) → asm_nextinstr(rs, r) == rs(r)",
    seq([gens, rw([next]), @tactics.match_accept_tac(gso)]))
  lemma("asmgen_nextinstr_inv1", r + rs + "asm_data_preg(r) → asm_nextinstr(rs, r) == rs(r)",
    seq([gens, @tactics.disch_tac, @tactics.match_mp_tac(thm("asmgen_nextinstr_inv")),
      @tactics.disch_tac, subst_vars(), @tactics.pop_assum(h => @tactics.mp_tac(h)), rw([data])]))
  lemma("asmgen_nextinstr_set_preg", rs + "∀ m : Mreg, ∀ v : Val, " + (
    $|asm_nextinstr(emap_set(asm_preg_of(m), v, rs), Asm_PC) == \{pc}
  ), rw([thm("asmgen_nextinstr_pc"), thm("emap_set"), @equal.gsym(thm("asmgen_preg_of_not_PC"))]))
  lemma("asmgen_undef_regs_other", r + "∀ rl : List[Asm_preg], " + rs + (
    #|(∀ r' : Asm_preg, MEM(r', rl) → !(r == r')) → asm_undef_regs(rl, rs, r) == rs(r)
  ), seq([
    gen, @lists.list_induct_tac, rw([@lists.thm("MEM"), thm("asm_undef_regs")]),
    op_meson([gso]),
  ]))
  // The singleton case in Coq is the cons equation with a true tail.
  rec_def("asmgen_preg_notin", @ind_types.thm("list_RECURSION"), (
    #|(asmgen_preg_notin : (Asm_preg, List[Mreg]) -> Bool)(r, NIL) == T &&
    #|asmgen_preg_notin(r, CONS(x, rl)) == (!(r == asm_preg_of(x)) && asmgen_preg_notin(r, rl))
  ))
  let list = r + "∀ rl : List[Mreg], "
  let all = "(∀ mr : Mreg, MEM(mr, rl) → !(r == asm_preg_of(mr)))"
  lemma("asmgen_preg_notin_charact", list + "asmgen_preg_notin(r, rl) == \{all}", seq([
    gen, @lists.list_induct_tac, rw([thm("asmgen_preg_notin"), @lists.thm("MEM")]), op_meson([]),
  ]))
  let notin = thm("asmgen_preg_notin_charact")
  lemma("asmgen_preg_of_notin", list + "(∀ mr : Mreg, !(r == asm_preg_of(mr))) → asmgen_preg_notin(r, rl)",
    seq([rw([notin]), op_meson([])]))
  lemma("asmgen_undef_regs_other_2", list + rs + (
    #|asmgen_preg_notin(r, rl) → asm_undef_regs(MAP(asm_preg_of, rl), rs, r) == rs(r)
  ), seq([
    gens, rw([notin]), @tactics.disch_tac, @tactics.match_mp_tac(thm("asmgen_undef_regs_other")),
    rw([@lists.thm("MEM_MAP")]), op_meson([]),
  ]))
}

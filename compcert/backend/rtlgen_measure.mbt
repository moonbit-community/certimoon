// CompCert v3.18, backend/RTLgenproof.v. See rtlgen.mbt for the license.
// Silent source steps decrease the combined statement and continuation
// size, or keep that size and decrease the active statement.

///|
fn prove_rtlgen_measure() -> Unit raise {
  rec_def("rtlgen_size_stmt", thm("cminorsel_stmt_recursion"), (
    #|(rtlgen_size_stmt : (Cminorsel_stmt) -> Num)(CminorSel_Sskip) == 0 &&
    #|rtlgen_size_stmt(CminorSel_Sassign(id, a)) == 1 &&
    #|rtlgen_size_stmt(CminorSel_Sstore(chunk, addr, al, b)) == 1 &&
    #|rtlgen_size_stmt(CminorSel_Scall(optid, sg, fnarg, al)) == 1 &&
    #|rtlgen_size_stmt(CminorSel_Stailcall(sg, fnarg, al)) == 1 &&
    #|rtlgen_size_stmt(CminorSel_Sbuiltin(res, ef, args)) == 1 &&
    #|rtlgen_size_stmt(CminorSel_Sseq(s1, s2)) == rtlgen_size_stmt(s1) + rtlgen_size_stmt(s2) + 1 &&
    #|rtlgen_size_stmt(CminorSel_Sifthenelse(c, s1, s2)) == rtlgen_size_stmt(s1) + rtlgen_size_stmt(s2) + 1 &&
    #|rtlgen_size_stmt(CminorSel_Sloop(s)) == rtlgen_size_stmt(s) + 1 &&
    #|rtlgen_size_stmt(CminorSel_Sblock(s)) == rtlgen_size_stmt(s) + 1 &&
    #|rtlgen_size_stmt(CminorSel_Sexit(n)) == 0 &&
    #|rtlgen_size_stmt(CminorSel_Sswitch(x)) == 1 &&
    #|rtlgen_size_stmt(CminorSel_Sreturn(opt_a)) == 1 &&
    #|rtlgen_size_stmt(CminorSel_Slabel(lbl, s)) == rtlgen_size_stmt(s) + 1 &&
    #|rtlgen_size_stmt(CminorSel_Sgoto(lbl)) == 1
  ))
  rec_def("rtlgen_size_cont", thm("cminorsel_cont_recursion"), (
    #|(rtlgen_size_cont : (Cminorsel_cont) -> Num)(CminorSel_Kstop) == 0 &&
    #|rtlgen_size_cont(CminorSel_Kseq(s, k)) == rtlgen_size_stmt(s) + rtlgen_size_cont(k) + 1 &&
    #|rtlgen_size_cont(CminorSel_Kblock(k)) == rtlgen_size_cont(k) + 1 &&
    #|rtlgen_size_cont(CminorSel_Kcall(optid, f, sp, e, k)) == 0
  ))
  rec_def("rtlgen_measure_state", thm("cminorsel_state_recursion"), (
    #|(rtlgen_measure_state : (Cminorsel_state) -> (Num, Num))(CminorSel_State(f, s, k, sp, e, m)) ==
    #|  (rtlgen_size_stmt(s) + rtlgen_size_cont(k), rtlgen_size_stmt(s)) &&
    #|rtlgen_measure_state(CminorSel_Callstate(fd, args, k, m)) == (0, 0) &&
    #|rtlgen_measure_state(CminorSel_Returnstate(v, k, m)) == (0, 0)
  ))
  def("rtlgen_lt_state", (
    #|rtlgen_lt_state == ((x : Cminorsel_state) => (y : Cminorsel_state) =>
    #|  (fn { (a, b) => fn { (c, d) => a < c || a == c && b < d } })(rtlgen_measure_state(x), rtlgen_measure_state(y)))
  ))
  let nat = @wf.thm("WF_num")
  let lex = @drule.match_mp(@wf.thm("WF_LEX"))(@bool.conj(nat, nat))
  let measure = @bool.ispecl(@list.List([@kernel.rand(@kernel.concl(lex)), @common.tm("rtlgen_measure_state")]),
    @wf.thm("WF_MEASURE_GEN"))
  lemma("rtlgen_lt_state_wf", "WF(rtlgen_lt_state)",
    seq([rw([thm("rtlgen_lt_state")]), @tactics.accept_tac(@bool.mp(measure, lex))]))
}

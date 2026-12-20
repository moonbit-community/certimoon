// CompCert v3.18, backend/RTLgen.v through new_reg. By Xavier Leroy,
// INRIA Paris-Rocquencourt. Copyright INRIA. Distributed under the
// INRIA Non-Commercial License Agreement. See LICENSE.
//
// HOL separates st_wf and the state_incr proof carried by Coq's OK
// from the executable data. A computation returns Res[(A, Rtlgen_state)].
// rtlgen_state_proof.mbt proves the invariants for the primitives and
// the rules for composing them. The graph can contain reserved nodes.

///|
fn define_rtlgen_state() -> Unit raise {
  datatype("rtlgen_state",
    "enum Rtlgen_state { Rtlgen_Mkstate(Positive, Positive, Ptree_tree[Rtl_instruction]) }")
  for (name, ty, field) in [
    ("nextreg", "Positive", "r"), ("nextnode", "Positive", "n"),
    ("code", "Ptree_tree[Rtl_instruction]", "code"),
  ] {
    def("rtlgen_st_" + name,
      "(rtlgen_st_\{name} : (Rtlgen_state) -> \{ty})(Rtlgen_Mkstate(r, n, code)) == \{field}")
  }
  def("rtlgen_st_wf", (
    #|∀ s : Rtlgen_state, rtlgen_st_wf(s) ==
    #|  (∀ pc : Positive, plt(pc, rtlgen_st_nextnode(s)) || ptree_get(pc, rtlgen_st_code(s)) == NONE)
  ))
  def("rtlgen_state_incr", (
    #|∀ s1 : Rtlgen_state, ∀ s2 : Rtlgen_state, rtlgen_state_incr(s1, s2) ==
    #|  (ple(rtlgen_st_nextnode(s1), rtlgen_st_nextnode(s2)) &&
    #|   ple(rtlgen_st_nextreg(s1), rtlgen_st_nextreg(s2)) &&
    #|   (∀ pc : Positive, ptree_get(pc, rtlgen_st_code(s1)) == NONE ||
    #|    ptree_get(pc, rtlgen_st_code(s2)) == ptree_get(pc, rtlgen_st_code(s1))))
  ))
}

///|
fn rtlgen_mon(ty : String) -> String {
  "(Rtlgen_state) -> Res[(\{ty}, Rtlgen_state)]"
}

///|
fn define_rtlgen_monad() -> Unit raise {
  def("rtlgen_ret", "∀ x : A, ∀ s : Rtlgen_state, rtlgen_ret(x, s) == OK((x, s))")
  def("rtlgen_error", (
    #|∀ err : List[Errcode], ∀ s : Rtlgen_state, rtlgen_error(err, s) == (Error(err) : Res[(A, Rtlgen_state)])
  ))
  def("rtlgen_bind", (
    $|∀ f : \{rtlgen_mon("A")}, ∀ g : (A) -> \{rtlgen_mon("B")}, ∀ s : Rtlgen_state,
    #|rtlgen_bind(f, g, s) == bind(f(s), (x : (A, Rtlgen_state)) => g(FST(x), SND(x)))
  ))
  def("rtlgen_bind2", (
    $|∀ f : \{rtlgen_mon("(A, B)")}, ∀ g : (A, B) -> \{rtlgen_mon("C")}, ∀ s : Rtlgen_state,
    #|rtlgen_bind2(f, g, s) == rtlgen_bind(f, (xy : (A, B)) => g(FST(xy), SND(xy)), s)
  ))
  def("rtlgen_handle_error", (
    $|∀ f : \{rtlgen_mon("A")}, ∀ g : \{rtlgen_mon("A")}, ∀ s : Rtlgen_state,
    #|rtlgen_handle_error(f, g, s) == (match f(s) { OK(x) => OK(x); Error(err) => g(s) })
  ))
}

///|
fn define_rtlgen_operations() -> Unit raise {
  def("rtlgen_init_state", "rtlgen_init_state == Rtlgen_Mkstate(XH, XH, ptree_empty)")
  def("rtlgen_add_instr", (
    #|∀ i : Rtl_instruction, ∀ s : Rtlgen_state, rtlgen_add_instr(i, s) ==
    #|  OK((rtlgen_st_nextnode(s), Rtlgen_Mkstate(rtlgen_st_nextreg(s), pos_succ(rtlgen_st_nextnode(s)),
    #|    ptree_set(rtlgen_st_nextnode(s), i, rtlgen_st_code(s)))))
  ))
  def("rtlgen_reserve_instr", (
    #|∀ s : Rtlgen_state, rtlgen_reserve_instr(s) ==
    #|  OK((rtlgen_st_nextnode(s), Rtlgen_Mkstate(rtlgen_st_nextreg(s), pos_succ(rtlgen_st_nextnode(s)),
    #|    rtlgen_st_code(s))))
  ))
  def("rtlgen_check_empty_node", (
    #|∀ s : Rtlgen_state, ∀ n : Positive,
    #|rtlgen_check_empty_node(s, n) == (ptree_get(n, rtlgen_st_code(s)) == NONE)
  ))
  def("rtlgen_update_instr", (
    #|∀ n : Positive, ∀ i : Rtl_instruction, ∀ s : Rtlgen_state,
    #|rtlgen_update_instr(n, i, s) ==
    #|  (if plt(n, rtlgen_st_nextnode(s)) && rtlgen_check_empty_node(s, n) {
    #|    OK((one, Rtlgen_Mkstate(rtlgen_st_nextreg(s), rtlgen_st_nextnode(s), ptree_set(n, i, rtlgen_st_code(s)))))
    $|  } else { Error(msg(\{@lib.coq_string("RTLgen.update_instr")})) })
  ))
  def("rtlgen_new_reg", (
    #|∀ s : Rtlgen_state, rtlgen_new_reg(s) ==
    #|  OK((rtlgen_st_nextreg(s), Rtlgen_Mkstate(pos_succ(rtlgen_st_nextreg(s)), rtlgen_st_nextnode(s),
    #|    rtlgen_st_code(s))))
  ))
}

// CompCert v3.18, backend/Selection.v and Selectionproof.v, switch
// translation, with lowlong from backend/SplitLong.vp by Xavier Leroy,
// INRIA Paris-Rocquencourt. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. See LICENSE.

///|
let selection_switch_binary : String = "(Cminorsel_expr, Int) -> Cminorsel_expr"

///|
let selection_switch_unary : String = "(Cminorsel_expr) -> Cminorsel_expr"

///|
fn selection_switch_ops(long : Bool) -> Array[String] {
  let arg = if long {
    "selectlong_longconst(integers_repr(n))"
  } else { "CminorSel_Eop(Ointconst(integers_repr(n)), CminorSel_Enil)" }
  let make = (name : String) => "((a : Cminorsel_expr) => (n : Int) => \{name}a, \{arg}))"
  if long {
    [make("selectlong_cmpl(Ceq, "), make("selectlong_cmplu(Clt, "), make("selectlong_subl("),
      "selection_switch_lowlong"]
  } else {
    [make("selectop_comp(Ceq, "), make("selectop_compu(Clt, "), make("selectop_sub("),
      "((a : Cminorsel_expr) => a)"]
  }
}

///|
fn define_selection_switch() -> Unit raise {
  def("selection_switch_lowlong", (
    #|∀ a : Cminorsel_expr, selection_switch_lowlong(a) == (match a {
    #|  CminorSel_Eop(Omakelong, CminorSel_Econs(hi, CminorSel_Econs(lo, CminorSel_Enil))) => lo;
    #|  other => CminorSel_Eop(Olowlong, CminorSel_Econs(other, CminorSel_Enil))
    #|})
  ))
  let binary = selection_switch_binary
  let unary = selection_switch_unary
  let sel = "selection_sel_switch(cmp_eq, cmp_ltu, sub, to_int, "
  rec_def("selection_sel_switch", thm("switch_comptree_recursion"), (
    $|(selection_sel_switch : (\{binary}, \{binary}, \{binary}, \{unary}, Num, Switch_comptree) ->
    #|  Cminorsel_exitexpr)(cmp_eq, cmp_ltu, sub, to_int, arg, Switch_CTaction(act)) == CminorSel_XEexit(act) &&
    $|\{sel}arg, Switch_CTifeq(key, act, more)) ==
    #|  CminorSel_XEcondition(selection_condexpr_of_expr(cmp_eq(CminorSel_Eletvar(arg), key)),
    $|    CminorSel_XEexit(act), \{sel}arg, more)) &&
    $|\{sel}arg, Switch_CTiflt(key, l, r)) ==
    #|  CminorSel_XEcondition(selection_condexpr_of_expr(cmp_ltu(CminorSel_Eletvar(arg), key)),
    $|    \{sel}arg, l), \{sel}arg, r)) &&
    $|\{sel}arg, Switch_CTjumptable(ofs, sz, tbl, more)) ==
    #|  CminorSel_XElet(sub(CminorSel_Eletvar(arg), ofs),
    #|    CminorSel_XEcondition(selection_condexpr_of_expr(cmp_ltu(CminorSel_Eletvar(0), sz)),
    $|      CminorSel_XEjumptable(to_int(CminorSel_Eletvar(0)), tbl), \{sel}SUC(arg), more)))
  ))
  for (name, long) in [("int", false), ("long", true)] {
    let fn_name = "selection_sel_switch_" + name
    def(fn_name, "∀ arg : Num, ∀ t : Switch_comptree, \{fn_name}(arg, t) == " +
      "selection_sel_switch(" + selection_switch_ops(long).join(", ") + ", arg, t)")
    let width = if long { 64 } else { 32 }
    let rel = "selection_r" + name
    def(rel, "∀ i : Int, ∀ v : Val, \{rel}(i, v) == " +
      "(∃ n : Word[\{width}], i == integers_unsigned(n) && v == V\{name}(n))")
  }
}

// CompCert v3.18, backend/Selection.v and Selectionproof.v, by Xavier
// Leroy, INRIA Paris-Rocquencourt. Copyright INRIA. Distributed under
// the INRIA Non-Commercial License Agreement. See LICENSE.
//
// Ported here are statement classification for if-conversion and
// recognition of direct calls and inline builtins. Self-assignment uses
// equality with Evar id. The sequence case is factored into seq_class.
// selection_classify.mbt proves eventually_step, classify_stmt_sound,
// classify_stmt_wt and classify_stmt_nolabel. The exec and class_effect
// predicates package the continuation quantifier and the three cases of
// classify_stmt_sound. The exec_* and class_effect_seq helpers compose
// the silent bounds. selection_call.mbt proves expr_is_addrof_ident_correct
// and classify_call_correct via symbol_call, inline_preserved and
// inline_target. The environment can be that of any linked program.
// selection_constant.mbt proves the constant case of sel_expr_correct.
// selection_memory.mbt covers loads and stores. selection_env.mbt proves
// environment preservation. selection_builtin.mbt packages translated
// arguments and proves the default builtin call. selection_unary.mbt
// and selection_binary*.mbt cover all unary and binary operations.
// selection_expr.mbt proves recursive expression and list translation.
// selection_condition.mbt and selection_select.mbt cover conditions and
// conditional selection. selection_known.mbt proves builtin dispatch
// and selection_if*.mbt proves if-conversion, including preservation of
// label absence. selection_switch*.mbt covers validated comparison
// trees and jump tables at both widths. selection_stmt.mbt translates
// statements, and selection_function.mbt translates typed bodies.
// selection_cont.mbt and selection_labels.mbt prove continuation and
// label correspondence. selection_lookup.mbt and selection_helpers.mbt
// check the runtime declarations. selection_program*.mbt proves
// program matching, typing and preservation of symbols, functions and
// helper declarations. selection_states.mbt relates states and proves
// initial and final state correspondence. selection_step*.mbt proves
// the execution diagram. selection_simulation.mbt lifts it to a forward
// simulation, composed with the Clight fragment in compiler_selection.mbt.

///|
fn define_selection_stmt_class() -> Unit raise {
  datatype("selection_stmt_class", (
    #|enum Selection_stmt_class {
    #|  Selection_SCskip;
    #|  Selection_SCassign(Positive, Cminor_expr);
    #|  Selection_SCother
    #|}
  ))
  def("selection_seq_class", (
    #|∀ a : Selection_stmt_class, ∀ b : Selection_stmt_class,
    #|selection_seq_class(a, b) == (if a == Selection_SCskip { b }
    #|  else { if b == Selection_SCskip { a } else { Selection_SCother } })
  ))
  rec_def("selection_classify_stmt", thm("cminor_stmt_recursion"), (
    #|(selection_classify_stmt : (Cminor_stmt) -> Selection_stmt_class)(Cminor_Sskip) == Selection_SCskip &&
    #|selection_classify_stmt(Cminor_Sassign(id, a)) ==
    #|  (if a == Cminor_Evar(id) { Selection_SCskip } else { Selection_SCassign(id, a) }) &&
    #|selection_classify_stmt(Cminor_Sstore(chunk, a, b)) == Selection_SCother &&
    #|selection_classify_stmt(Cminor_Scall(dst, sg, f, al)) == Selection_SCother &&
    #|selection_classify_stmt(Cminor_Stailcall(sg, f, al)) == Selection_SCother &&
    #|selection_classify_stmt(Cminor_Sbuiltin(dst, ef, al)) ==
    #|  (match (dst, ef) { (NONE, EF_debug(kind, text, ts)) => Selection_SCskip; (d, fn1) => Selection_SCother }) &&
    #|selection_classify_stmt(Cminor_Sseq(s1, s2)) ==
    #|  selection_seq_class(selection_classify_stmt(s1), selection_classify_stmt(s2)) &&
    #|selection_classify_stmt(Cminor_Sifthenelse(a, s1, s2)) == Selection_SCother &&
    #|selection_classify_stmt(Cminor_Sloop(s)) == Selection_SCother &&
    #|selection_classify_stmt(Cminor_Sblock(s)) == Selection_SCother &&
    #|selection_classify_stmt(Cminor_Sexit(n)) == Selection_SCother &&
    #|selection_classify_stmt(Cminor_Sswitch(sz, a, cases, dfl)) == Selection_SCother &&
    #|selection_classify_stmt(Cminor_Sreturn(oa)) == Selection_SCother &&
    #|selection_classify_stmt(Cminor_Slabel(lbl, s)) == Selection_SCother &&
    #|selection_classify_stmt(Cminor_Sgoto(lbl)) == Selection_SCother
  ))
  def("selection_nolabel", (
    #|∀ s : Cminor_stmt, selection_nolabel(s) ==
    #|  (∀ lbl : Positive, ∀ k : Cminor_cont, cminor_find_label(lbl, s, k) == NONE)
  ))
  def("selection_eventually", (
    #|∀ ge : Cminor_genv, selection_eventually(ge) == smallstep_eventually(cminor_step, cminor_final_state, ge)
  ))
}

///|
let selection_defmap : String = "Ptree_tree[Globdef[Cminor_fundef, Unit]]"

///|
fn define_selection_call_kind() -> Unit raise {
  datatype("selection_call_kind", (
    #|enum Selection_call_kind {
    #|  Selection_Call_default;
    #|  Selection_Call_imm(Positive);
    #|  Selection_Call_builtin(External_function)
    #|}
  ))
  def("selection_expr_is_addrof_ident", (
    #|∀ a : Cminor_expr, selection_expr_is_addrof_ident(a) == (match a {
    #|  Cminor_Econst(Cminor_Oaddrsymbol(id, ofs)) => if ofs == integers_zero { SOME(id) } else { NONE };
    #|  other => NONE
    #|})
  ))
  def("selection_classify_call", (
    $|∀ dm : \{selection_defmap}, ∀ a : Cminor_expr, selection_classify_call(dm, a) ==
    #|  (match selection_expr_is_addrof_ident(a) {
    #|    NONE => Selection_Call_default;
    #|    SOME(id) => match ptree_get(id, dm) {
    #|      SOME(Gfun(External(ef))) => if ef_inline(ef) { Selection_Call_builtin(ef) } else { Selection_Call_imm(id) };
    #|      other => Selection_Call_imm(id)
    #|    }
    #|  })
  ))
}

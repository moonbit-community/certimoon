// CompCert v3.18, Selectionproof.v, match_cont and match_call_cont.
// See selection.mbt for the license. Inline the stop and call clauses
// into match_cont to remove mutual recursion. A saved caller records
// the definition map of its own compilation unit and its own typing
// environment. The current map and types are immaterial at a call.

///|
let selection_cont_params : String = selection_stmt_params +
  "∀ p : Cminor_program, ∀ k : Cminor_cont, ∀ tk : Cminorsel_cont, "

///|
let selection_cont_args : String = selection_stmt_args + ", p"

///|
let selection_cont : String = "selection_match_cont(\{selection_cont_args}, k, tk)"

///|
let selection_call_params : String = selection_options + "∀ p : Cminor_program, "

///|
let selection_call_args : String = "reloc, size, heuristic, compile, p"

///|
fn define_selection_match_cont() -> Unit raise {
  let opts = "(Positive) -> Bool, Bool, \{selection_if_heuristic}, \{selection_switch_compiler}"
  let params = selection_stmt_params + "∀ p : Cminor_program, "
  let cont = "Cminor_cont, Cminorsel_cont"
  let ctx = selection_cont_args
  let args = "reloc, size, heuristic, compile, prog_defmap(src)"
  let saved = (
    #|∀ src : Cminor_program, ∀ env1 : (Positive) -> Typ, ∀ id : Option[Positive],
    #|∀ f : Cminor_function, ∀ tf : Cminorsel_function, ∀ sp : Val,
    #|∀ e : Cminor_env, ∀ te : Cminor_env, ∀ k : Cminor_cont, ∀ tk : Cminorsel_cont,
    #|linkorder_program(linker_fundef, linker_unit, src, p) &&
    $|selection_sel_function(\{args}, f) == OK(tf) && cminortyping_type_function(f) == OK(env1) &&
    $|selection_match_cont(\{args}, cminortyping_known_id(f), env1, p, k, tk) &&
    #|selection_env_lessdef(e, te) →
  )
  let call = "Cminor_Kcall(id, f, sp, e, k), CminorSel_Kcall(id, tf, sp, te, tk)"
  let stop = "Cminor_Kstop, CminorSel_Kstop"
  relation("selection_match_cont",
    "(\{opts}, \{selection_defmap}, Ptree_tree[Unit], \{cmty_te}, Cminor_program, \{cont}) -> Bool", [
      selection_cont_params + (
        #|∀ s : Cminor_stmt, ∀ kont : Cminorsel_stmt, ∀ ts : Cminorsel_stmt,
        $|selection_sel_stmt(\{selection_stmt_args}, s, kont) == OK(ts) && \{selection_cont} →
        $|  selection_match_cont(\{ctx}, Cminor_Kseq(s, k), CminorSel_Kseq(ts, tk))
      ),
      selection_cont_params + selection_cont +
        " → selection_match_cont(\{ctx}, Cminor_Kblock(k), CminorSel_Kblock(tk))",
      params + "selection_match_cont(\{ctx}, \{stop})",
      params + saved + "selection_match_cont(\{ctx}, \{call})",
    ])
  relation("selection_match_call_cont", "(\{opts}, Cminor_program, \{cont}) -> Bool", [
    selection_call_params + "selection_match_call_cont(\{selection_call_args}, \{stop})",
    selection_call_params + saved + "selection_match_call_cont(\{selection_call_args}, \{call})",
  ])
}

///|
fn prove_selection_match_cont() -> Unit raise {
  let rules = thm("selection_match_cont_rules")
  let cases = @bool.conjuncts_rule(rules).to_array()
  let induct = @ind_defs.derive_strong_induction((rules, thm("selection_match_cont_induct")))
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let (stop, call) = @bool.conj_pair(thm("selection_match_call_cont_rules"))
  let args = selection_call_args
  lemma("selection_match_cont_other", selection_call_params + (
    #|∀ k : Cminor_cont, ∀ tk : Cminorsel_cont,
    $|selection_match_call_cont(\{args}, k, tk) →
    $|  (∀ dm : \{selection_defmap}, ∀ ki : Ptree_tree[Unit], ∀ env : \{cmty_te}, \{selection_cont})
  ), seq([
    @tactics.match_mp_tac(thm("selection_match_call_cont_induct")),
    rw([cases[2]]), strip, op_meson([cases[3]]),
  ]))
  lemma("selection_call_cont_commut", selection_cont_params + selection_cont + (
    $| → selection_match_call_cont(\{args}, cminor_call_cont(k), cminorsel_call_cont(tk))
  ), seq([
    @tactics.match_mp_tac(induct), rw([thm("cminor_call_cont"), thm("cminorsel_call_cont"), stop]),
    strip, op_meson([call]),
  ]))
  lemma("selection_match_is_call_cont", selection_cont_params + selection_cont + (
    $| → cminor_is_call_cont(k) → selection_match_call_cont(\{args}, k, tk) && cminorsel_is_call_cont(tk)
  ), seq([
    @tactics.match_mp_tac(induct), rw([thm("cminor_is_call_cont"), thm("cminorsel_is_call_cont"), stop]),
    strip, op_meson([call]),
  ]))
}

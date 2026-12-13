// CompCert v3.18, backend/RTLgenproof.v. See rtlgen.mbt for the license.
// A continuation records both the local control-flow targets and the
// correspondence between callers and saved RTL register files.

///|
fn define_rtlgen_states() -> Unit raise {
  let code = "∀ c : Ptree_tree[Rtl_instruction], ∀ map : Rtlgen_mapping, "
  let stack = "∀ cs : List[Rtl_stackframe], "
  let entries = "∀ ngoto : Ptree_tree[Positive], ∀ nret : Positive, ∀ rret : Option[Positive], "
  let targets = "∀ nexits : List[Positive], " + entries
  let src = "∀ f : Cminorsel_function, "
  let tgt = "∀ tf : Rtl_function, "
  let sp = "∀ sp : Val, ∀ e : Cminor_env, "
  let regs = "∀ rs : \{rtlgen_rs}, "
  let k = "∀ k : Cminorsel_cont, "
  let opt = "∀ optid : Option[Positive], " + src + sp + k
  let call = "CminorSel_Kcall(optid, f, sp, e, k)"
  let frame = "rtlgen_tr_fun(tf, map, f, ngoto, nret, rret)"
  relation("rtlgen_tr_fun", (
    #|(Rtl_function, Rtlgen_mapping, Cminorsel_function, Ptree_tree[Positive], Positive, Option[Positive]) -> Bool
  ), [tgt + "∀ map : Rtlgen_mapping, " + src + entries + (
    #|∀ nentry : Positive, ∀ r : Positive, rret == rtlgen_ret_reg(cminorsel_fn_sig(f), r) &&
    #|rtlgen_tr_stmt(rtl_fn_code(tf), map, cminorsel_fn_body(f), nentry, nret, NIL, ngoto, nret, rret) &&
    $|rtl_fn_stacksize(tf) == cminorsel_fn_stackspace(f) → \{frame}
  )])
  let tail = "ngoto, nret, rret, cs)"
  let here = "rtlgen_tr_cont(c, map, "
  let ret = "ptree_get(nret, c) == SOME(Ireturn(rret)) && "
  let cont = [
    code + "∀ s : Cminorsel_stmt, " + k + "∀ nd : Positive, " + targets + stack + (
      #|∀ n : Positive, rtlgen_tr_stmt(c, map, s, nd, n, nexits, ngoto, nret, rret) &&
      $|\{here}k, n, nexits, \{tail} → \{here}CminorSel_Kseq(s, k), nd, nexits, \{tail}
    ),
    code + k + "∀ nd : Positive, " + targets + stack + (
      $|\{here}k, nd, nexits, \{tail} → \{here}CminorSel_Kblock(k), nd, CONS(nd, nexits), \{tail}
    ),
    code + entries + stack + ret + (
      $|rtlgen_match_stacks(CminorSel_Kstop, cs) → \{here}CminorSel_Kstop, nret, NIL, \{tail}
    ),
    code + opt + entries + stack + ret + (
      $|rtlgen_match_stacks(\{call}, cs) → \{here}\{call}, nret, NIL, \{tail}
    ),
  ]
  let stacks = [
    "rtlgen_match_stacks(CminorSel_Kstop, (NIL : List[Rtl_stackframe]))",
    opt + "∀ r : Positive, " + tgt + "∀ n : Positive, " + regs + stack + "∀ map : Rtlgen_mapping, " + targets + (
      $|rtlgen_map_wf(map) && \{frame} && rtlgen_match_env(map, e, NIL, rs) &&
      $|rtlgen_reg_map_ok(map, r, optid) && rtlgen_tr_cont(rtl_fn_code(tf), map, k, n, nexits, \{tail} →
      $|rtlgen_match_stacks(\{call}, CONS(Stackframe(r, tf, sp, n, rs), cs))
    ),
  ]
  let (rules, induction, cases) = @ind_defs.new_inductive_definition(
    @common.tm("(" + (cont + stacks).join(") && (") + ")"),
  )
  record_cminorsel_clauses(rules, [("rtlgen_tr_cont_rules", 4), ("rtlgen_match_stacks_rules", 2)], "relation")
  record("rtlgen_tr_cont_induct", induction, "relation")
  record_cminorsel_clauses(cases, [("rtlgen_tr_cont_cases", 1), ("rtlgen_match_stacks_cases", 1)], "relation")
  let likely = "∀ likely : \{rtlgen_likely}, "
  let mem = "∀ m : Mem, ∀ tm : Mem, "
  let match_state = "rtlgen_match_states(likely, "
  relation("rtlgen_match_states", "(\{rtlgen_likely}, Cminorsel_state, Rtl_state) -> Bool", [
    likely + src + "∀ s : Cminorsel_stmt, " + k + sp + mem + stack + tgt + "∀ ns : Positive, " +
      regs + "∀ map : Rtlgen_mapping, ∀ ncont : Positive, " + targets + (
        #|rtlgen_map_wf(map) &&
        $|rtlgen_tr_stmt(rtl_fn_code(tf), map, s, ns, ncont, nexits, ngoto, nret, rret) && \{frame} &&
        $|rtlgen_tr_cont(rtl_fn_code(tf), map, k, ncont, nexits, \{tail} &&
        #|rtlgen_match_env(map, e, NIL, rs) && mem_extends(m, tm) →
        $|\{match_state}CminorSel_State(f, s, k, sp, e, m), State(cs, tf, sp, ns, rs, tm))
      ),
    likely + "∀ f : Cminorsel_fundef, ∀ args : List[Val], ∀ targs : List[Val], " + k + mem + stack + (
      #|∀ tf : Fundef[Rtl_function], rtlgen_transl_fundef(likely, f) == OK(tf) &&
      #|rtlgen_match_stacks(k, cs) && val_lessdef_list(args, targs) && mem_extends(m, tm) →
      $|\{match_state}CminorSel_Callstate(f, args, k, m), Callstate(cs, tf, targs, tm))
    ),
    likely + "∀ v : Val, ∀ tv : Val, " + k + mem + stack + (
      #|rtlgen_match_stacks(k, cs) && val_lessdef(v, tv) && mem_extends(m, tm) →
      $|\{match_state}CminorSel_Returnstate(v, k, m), Returnstate(cs, tv, tm))
    ),
  ])
}

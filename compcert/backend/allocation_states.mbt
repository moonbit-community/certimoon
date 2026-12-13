// CompCert v3.18, backend/Allocproof.v, simulation relation.
// See allocation.mbt for the license. A suspended caller carries
// the continuation for moving the returned value into place.

///|
fn define_allocation_states() -> Unit raise {
  let params = "∀ ra : \{allocation_regalloc_ty}, ∀ tge : Ltl_genv, "
  let src = "∀ s : List[Rtl_stackframe], "
  let tgt = "∀ ts : List[Ltl_stackframe], "
  let frame = "∀ f : Rtl_function, ∀ sp : Val, ∀ pc : Positive, ∀ rs : \{rtlgen_rs}, "
  let locs = "∀ ls : Ltl_locset, "
  let witnesses = "∀ an : \{allocation_map_ty}, ∀ e : Allocation_eqs, ∀ env : \{cmty_te}, "
  let matched = (
    #|allocation_match_stackframes(ra, tge, s, ts, ltl_fn_sig(tf)) &&
    #|allocation_transf_function(ra, f) == OK(tf) &&
    #|allocation_analyze(f, env, allocation_pair_codes(f, tf)) == SOME(an) &&
    #|allocation_transfer(f, env, allocation_pair_codes(f, tf), pc, pmap_get(pc, an)) == OK(e) &&
  )
  let typed = "rtltyping_wt_function(f, env) && rtltyping_wt_regset(env, rs)"
  let result = "map_rpair(R, loc_result(sg))"
  let caller = "agree_callee_save(ltl_parent_locset(ts), ls) && mem_extends(m, m') && "
  let ty = "\{allocation_regalloc_ty}, Ltl_genv, "
  relation("allocation_match_stackframes", "(\{ty}List[Rtl_stackframe], List[Ltl_stackframe], Signature) -> Bool", [
    params + "∀ sg : Signature, sig_res(sg) == Xint → allocation_match_stackframes(ra, tge, NIL, NIL, sg)",
    params + "∀ res : Positive, " + frame + src + "∀ tf : Ltl_function, ∀ bb : Ltl_bblock, " +
    locs + tgt + "∀ sg : Signature, " + witnesses + matched + typed + " && " + (
      #|env(res) == proj_sig_res(sg) &&
      #|(∀ v : Val, ∀ ls1 : Ltl_locset, ∀ m : Mem,
      $|   val_lessdef(v, locmap_getpair(\{result}, ls1)) → val_has_type(v, env(res)) →
      #|   agree_callee_save(ls, ls1) →
      #|   (∃ ls2 : Ltl_locset,
      #|      smallstep_star(ltl_step, tge, Ltl_Block(ts, tf, sp, bb, ls1, m), NIL,
      #|        Ltl_State(ts, tf, sp, pc, ls2, m)) &&
      #|      allocation_satisf(pmap_set(res, v, rs), ls2, e))) →
      #|allocation_match_stackframes(ra, tge, CONS(Stackframe(res, f, sp, pc, rs), s),
      #|  CONS(Ltl_Stackframe(tf, sp, ls, bb), ts), sg)
    ),
  ])
  relation("allocation_match_states", "(\{ty}Rtl_state, Ltl_state) -> Bool", [
    params + src + frame + "∀ m : Mem, " + tgt + "∀ tf : Ltl_function, " + locs + "∀ m' : Mem, " +
    witnesses + matched + "allocation_satisf(rs, ls, e) && mem_extends(m, m') && " + typed + " → " + (
      #|allocation_match_states(ra, tge, State(s, f, sp, pc, rs, m), Ltl_State(ts, tf, sp, pc, ls, m'))
    ),
    params + src + "∀ f : Fundef[Rtl_function], ∀ args : List[Val], ∀ m : Mem, " + tgt +
    "∀ tf : Ltl_fundef, " + locs + "∀ m' : Mem, " + (
      #|allocation_match_stackframes(ra, tge, s, ts, ltl_funsig(tf)) &&
      #|allocation_transf_fundef(ra, f) == OK(tf) &&
      #|val_lessdef_list(args, MAP((p : Rpair[Loc]) => locmap_getpair(p, ls), loc_arguments(ltl_funsig(tf)))) &&
      $|\{caller}val_has_type_list(args, proj_sig_args(ltl_funsig(tf))) →
      #|allocation_match_states(ra, tge, Callstate(s, f, args, m), Ltl_Callstate(ts, tf, ls, m'))
    ),
    params + src + "∀ res : Val, ∀ m : Mem, " + tgt + locs + "∀ m' : Mem, ∀ sg : Signature, " + (
      #|allocation_match_stackframes(ra, tge, s, ts, sg) &&
      $|val_lessdef(res, locmap_getpair(\{result}, ls)) &&
      $|\{caller}val_has_type(res, proj_sig_res(sg)) →
      #|allocation_match_states(ra, tge, Returnstate(s, res, m), Ltl_Returnstate(ts, ls, m'))
    ),
  ])
  // HOL's inductive package takes one implication per constructor.
  // Export the individual curried introductions used by the simulation.
  let curry = @simp.rewrite_rule(@list.List([@equal.gsym(@theorems.thm("IMP_IMP"))]))
  for (name, labels) in [
    ("allocation_match_stackframes", ["nil", "cons"]),
    ("allocation_match_states", ["intro", "call", "return"]),
  ] {
    let rules = @bool.conjuncts_rule(thm(name + "_rules")).to_array()
    for i, label in labels {
      record(name + "_" + label, curry(rules[i]), "lemma")
    }
  }
}

///|
fn prove_allocation_states() -> Unit raise {
  let params = "∀ ra : \{allocation_regalloc_ty}, ∀ tge : Ltl_genv, "
  let stacks = params + "∀ s : List[Rtl_stackframe], ∀ ts : List[Ltl_stackframe], ∀ sg : Signature, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma("allocation_match_stackframes_change_sig", stacks + (
    #|∀ sg' : Signature, allocation_match_stackframes(ra, tge, s, ts, sg) →
    #|sig_res(sg') == sig_res(sg) → allocation_match_stackframes(ra, tge, s, ts, sg')
  ), seq([
    gens, @tactics.disch_then(h => @tactics.disch_then(eq => seq([
      @tactics.mp_tac(h), @simp.once_rewrite_tac(@list.List([thm("allocation_match_stackframes_cases")])),
      rw([eq, thm("proj_sig_res"), @drule.match_mp(thm("loc_result_exten"))(eq)]),
    ]))),
  ]))
  let tm = @common.tm
  let ra = "∀ ra : \{allocation_regalloc_ty}, "
  let funcs = ra + "∀ f : Rtl_function, ∀ tf : Ltl_function, allocation_transf_function(ra, f) == OK(tf) → "
  let spec = [thm("allocation_transf_function_spec"), thm("allocation_entry_spec")]
  for field in ["sig", "stacksize"] {
    lemma("allocation_\{field}_transf_function", funcs + "ltl_fn_\{field}(tf) == rtl_fn_\{field}(f)", seq([
      gens, @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(thm("allocation_transf_function_inv"))(h))),
      rw(spec), @tactics.strip_tac, kildall_asm_rw([]),
    ]))
  }
  lemma("allocation_match_stackframes_wt", stacks + (
    #|allocation_match_stackframes(ra, tge, s, ts, sg) → rtltyping_wt_stackframes(s, sg)
  ), seq([
    @tactics.match_mp_tac(thm("allocation_match_stackframes_induct")),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      rw([thm("rtltyping_wt_stackframes")]),
      seq([
        gens, rw([thm("rtltyping_wt_stackframes_cons")]), @tactics.disch_then(h => {
          let xs = @bool.conjuncts_rule(h).to_array()
          let sig_eq = @drule.match_mp(thm("allocation_sig_transf_function"))(xs[1])
          seq([@tactics.exists_tac(tm("(env : \{cmty_te})")), rw([@equal.sym(sig_eq), xs[0], xs[4], xs[5], xs[6]])])
        }),
      ]),
    ])),
  ]))
  lemma("allocation_match_states_wt", params + (
    #|∀ st : Rtl_state, ∀ tst : Ltl_state,
    #|allocation_match_states(ra, tge, st, tst) → rtltyping_wt_state(st)
  ), seq([
    @tactics.match_mp_tac(thm("allocation_match_states_induct")), rw([thm("rtltyping_wt_state")]),
    @tactics.repeat_tac(@tactics.conj_tac), gens,
    @tactics.disch_then(h => {
      let xs = @bool.conjuncts_rule(h).to_array()
      let stack = @drule.match_mp(thm("allocation_match_stackframes_wt"))(xs[0])
      match xs.length() {
        8 => {
          let sig_eq = @drule.match_mp(thm("allocation_sig_transf_function"))(xs[1])
          seq([@tactics.exists_tac(tm("(env : \{cmty_te})")), rw([@equal.sym(sig_eq), stack, xs[6], xs[7]])])
        }
        6 => {
          let (wt, sig_eq) = @bool.conj_pair(@drule.match_mp(thm("allocation_transf_fundef_wt"))(xs[1]))
          rw([@equal.sym(sig_eq), stack, wt, xs[5]])
        }
        _ => seq([@tactics.exists_tac(tm("(sg : Signature)")), rw([stack, xs[4]])])
      }
    }),
  ]))
}

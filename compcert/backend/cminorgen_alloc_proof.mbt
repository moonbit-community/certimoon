// CompCert v3.18, Cminorgenproof.v, allocating a Cminor stack block
// and extending the injection for individual Csharpminor locals.
// See cminorgen.mbt for the license.

///|
fn prove_cminorgen_callstack_alloc_right() -> Unit raise {
  let inj = op_injection_type
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let zero = "int_of_num(0)"
  let height = "mem_nextblock(m)"
  let next = "mem_nextblock(tm)"
  let empty = "csharpminor_empty_env"
  let args = "∀ f : \{inj}, ∀ m : Mem, ∀ tm : Mem, "
  let domain = "(∀ id : Positive, ptree_get(id, ce) == NONE)"
  let cleared = [thm("csharpminor_empty_env"), thm("ptree_gempty"), @ind_types.distinctness("option")]
  lemma("cminorgen_match_env_empty",
    args + (
      $|∀ ce : Cminorgen_compilenv, mem_inject(f, m, tm) → \{domain} →
      $|cminorgen_match_env(f, ce, \{empty}, \{next}, \{height}, \{height})
    ),
    seq([
      gens, @tactics.disch_tac, @tactics.disch_tac,
      @simp.asm_rewrite_tac(@list.List(cleared + [thm("cminorgen_match_env"), thm("cminorgen_match_var"), thm("Ple_refl")])),
      strip, op_meson([thm("mem_valid_block_inject_2"), thm("mem_valid_block"), thm("Plt_strict")]),
    ]))
  let alloc = "mem_alloc(tm, \{zero}, sz) == (tm', sp)"
  lemma("cminorgen_stack_change_alloc_right",
    args + (
      $|∀ tm' : Mem, ∀ sp : Positive, ∀ sz : Int, \{alloc} →
      $|cminorgen_stack_change(f, m, tm, f, m, tm', \{height}, sp)
    ),
    seq([
      gens, @tactics.disch_then(h => seq([
        rw([thm("cminorgen_stack_change"), thm("inject_incr_refl")]), strip,
        op_meson([cminorgen_apply("mem_perm_alloc_1", [h])]),
      ])),
    ]))
  let vars = "∀ ce : Cminorgen_compilenv, ∀ tf : Cminor_function, ∀ le : Csharpminor_temp_env, ∀ te : Cminor_env, "
  let frame = "Cminorgen_Frame(ce, tf, \{empty}, le, te, sp, \{height}, \{height})"
  lemma("cminorgen_match_callstack_alloc_right",
    cminorgen_stack_args + vars + (
      $|∀ cs : Cminorgen_callstack, ∀ tm' : Mem, ∀ sp : Positive,
      $|cminorgen_match_callstack(ge, f, m, tm, cs, \{height}, \{next}) →
      $|mem_alloc(tm, \{zero}, cminor_fn_stackspace(tf)) == (tm', sp) →
      $|mem_inject(f, m, tm) → cminorgen_match_temps(f, le, te) → \{domain} →
      $|cminorgen_match_callstack(ge, f, m, tm', CONS(\{frame}, cs), \{height}, mem_nextblock(tm'))
    ),
    seq([
      gens, @tactics.disch_then(stack => @tactics.disch_then(allocated => {
        let result = cminorgen_apply("mem_alloc_result", [allocated])
        let nextblock = cminorgen_apply("mem_nextblock_alloc", [allocated])
        let perms = cminorgen_apply("mem_perm_alloc_2", [allocated])
        let change = cminorgen_apply("cminorgen_stack_change_alloc_right", [allocated])
        let rewrite = @simp.rewrite_rule(@list.List([result]))
        let lift = cminorgen_apply("cminorgen_match_callstack_change", [stack])
        let empty_match = @simp.rewrite_rule(@list.List(cleared))(thm("cminorgen_match_env_empty"))
        seq([
          rw([thm("cminorgen_match_callstack_cons"), result, nextblock, thm("Ple_refl"),
              thm("Plt_succ"), thm("cminorgen_match_bounds"), thm("cminorgen_padding_freeable")] + cleared),
          strip, op_meson([empty_match, rewrite(perms), lift, rewrite(change)]),
        ])
      })),
    ]))
}

///|
fn prove_cminorgen_local_alloc() -> Unit raise {
  let inj = op_injection_type
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let apply = cminorgen_apply
  let eqs = [@ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]
  let args = "∀ m : Mem, ∀ m' : Mem, ∀ b : Positive, ∀ sz : Int, "
  let alloc = "mem_alloc(m, int_of_num(0), sz) == (m', b)"
  let ctx = "∀ f : \{inj}, ∀ g : \{inj}, ∀ sp : Positive, ∀ ofs : Int, "
  let same = "(∀ x : Positive, !(x == b) → g(x) == f(x))"
  let earlier = @tactics.prove(@common.tm(
    "∀ x : Positive, ∀ lo : Positive, ∀ b : Positive, plt(x, lo) → ple(lo, b) → !(x == b)"),
    op_meson([thm("Plt_Ple_trans"), thm("Plt_ne")]))
  lemma("cminorgen_stack_change_alloc_left",
    args + ctx + (
      $|∀ tm : Mem, ∀ lo : Positive, \{alloc} → ple(lo, mem_nextblock(m)) →
      $|inject_incr(f, g) → g(b) == SOME((sp, ofs)) → \{same} →
      $|  cminorgen_stack_change(f, m, tm, g, m', tm, lo, sp)
    ),
    seq([
      gens, @tactics.disch_then(h => {
        let result = apply("mem_alloc_result", [h])
        let old = apply("mem_perm_alloc_4", [h])
        let unequal = @tactics.prove(@common.tm(
          "∀ x : Positive, ∀ y : Positive, ∀ d : Int, ∀ z : Int, plt(x, y) → !(SOME((x, d)) == SOME((y, z)))"),
          seq([rw(eqs), op_meson([thm("Plt_ne")])]))
        seq([
          rw([thm("cminorgen_stack_change")]), strip,
          op_meson([old, @equal.sym(result), earlier, unequal]),
        ])
      }),
    ]))
  let vars = "∀ id : Positive, ∀ e : Csharpminor_env, "
  let target = "ptree_set(id, (b, sz), e)"
  lemma("cminorgen_match_bounds_alloc",
    args + vars + (
      $|∀ ce : Cminorgen_compilenv, ∀ f : \{inj}, ∀ sp : Positive, ∀ lo : Positive,
      $|\{alloc} → cminorgen_match_env(f, ce, e, sp, lo, mem_nextblock(m)) →
      $|cminorgen_match_bounds(e, m) → cminorgen_match_bounds(\{target}, m')
    ),
    seq([
      gens, @tactics.disch_then(h => @tactics.disch_then(env => {
        let fields = @simp.rewrite_rule(@list.List([@equal.sym(apply("mem_alloc_result", [h]))]))(
          apply("cminorgen_me_bounded", [env]))
        let fresh = apply("mem_perm_alloc_3", [h])
        let old = apply("mem_perm_alloc_4", [h])
        seq([
          rw([thm("cminorgen_match_bounds"), thm("ptree_gsspec")]),
          @tactics.disch_tac, gens, @class.cond_cases_tac, rw(eqs),
          @tactics.assume_tac(fresh), @tactics.assume_tac(old), @tactics.assume_tac(fields),
          strip, subst_vars(), op_meson([thm("Plt_ne")]),
        ])
      })),
    ]))
  lemma("cminorgen_reachable_set",
    vars + (
      $|∀ f : \{inj}, ∀ sp : Positive, ∀ x : Int, ∀ v : (Positive, Int),
      $|ptree_get(id, e) == NONE → cminorgen_is_reachable_from_env(f, e, sp, x) →
      $|cminorgen_is_reachable_from_env(f, ptree_set(id, v, e), sp, x)
    ),
    seq([
      rw([thm("cminorgen_is_reachable_from_env")]), strip,
      op_meson([thm("ptree_gso"), @ind_types.distinctness("option")]),
    ]))
  lemma("cminorgen_padding_freeable_alloc",
    vars + (
      $|∀ f : \{inj}, ∀ g : \{inj}, ∀ sp : Positive, ∀ n : Int, ∀ tm : Mem, ∀ v : (Positive, Int),
      $|ptree_get(id, e) == NONE → inject_incr(f, g) → cminorgen_padding_freeable(f, e, tm, sp, n) →
      $|cminorgen_padding_freeable(g, ptree_set(id, v, e), tm, sp, n)
    ),
    seq([rw([thm("cminorgen_padding_freeable")]), strip,
      op_meson([thm("cminorgen_reachable_incr"), thm("cminorgen_reachable_set")])]))
}

///|
fn prove_cminorgen_callstack_alloc_left() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let apply = cminorgen_apply
  let old = "Cminorgen_Frame(ptree_remove(id, ce), tf, e, le, te, sp, lo, mem_nextblock(m))"
  let new_frame = "Cminorgen_Frame(ce, tf, ptree_set(id, (b, sz), e), le, te, sp, lo, mem_nextblock(m'))"
  let args = (
    $|∀ g : \{op_injection_type}, ∀ id : Positive, ∀ ce : Cminorgen_compilenv, ∀ tf : Cminor_function,
    $|∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ te : Cminor_env, ∀ sp : Positive,
    $|∀ lo : Positive, ∀ cs : Cminorgen_callstack, ∀ sz : Int, ∀ m' : Mem, ∀ b : Positive, ∀ ofs : Int,
  )
  lemma("cminorgen_match_callstack_alloc_left",
    cminorgen_stack_args + args + (
      $|cminorgen_match_callstack(ge, f, m, tm, CONS(\{old}, cs), mem_nextblock(m), mem_nextblock(tm)) →
      $|mem_alloc(m, int_of_num(0), sz) == (m', b) → ptree_get(id, ce) == SOME(ofs) →
      $|inject_incr(f, g) → g(b) == SOME((sp, ofs)) → (∀ x : Positive, !(x == b) → g(x) == f(x)) →
      $|ptree_get(id, e) == NONE →
      $|cminorgen_match_callstack(ge, g, m', tm, CONS(\{new_frame}, cs), mem_nextblock(m'), mem_nextblock(tm))
    ),
    seq([
      gens, rw([thm("cminorgen_match_callstack_cons")]),
      cminorgen_intros(7, h => {
        let frame = @bool.conjuncts_rule(h[0]).to_array()
        let (alloc, slot, inc, map, other, free) = (h[1], h[2], h[3], h[4], h[5], h[6])
        let env = frame[3]
        let le = apply("cminorgen_me_low_high", [env])
        let change = @bool.spec(tm("(tm : Mem)"),
          apply("cminorgen_stack_change_alloc_left", [alloc, le, inc, map, other]))
        rw([
          thm("Ple_refl"), frame[1], apply("cminorgen_match_temps_invariant", [frame[2], inc]),
          apply("cminorgen_match_env_alloc", [env, alloc, slot, inc, map, other, free]),
          apply("cminorgen_match_bounds_alloc", [alloc, env, frame[4]]),
          apply("cminorgen_padding_freeable_alloc", [free, inc, frame[5]]),
          apply("cminorgen_match_callstack_change", [frame[6], change]),
        ])
      }),
    ]))
}

// Cminorgenproof.v, preservation of call stacks. See cminorgen.mbt
// for the license. The common invariant only requires preserving freeable
// permissions outside the injection's reach. This covers external calls
// and ordinary changes by the same induction on the frames.

///|
let cminorgen_change_args : String =
  "∀ f : \{op_injection_type}, ∀ m : Mem, ∀ tm : Mem, ∀ g : \{op_injection_type}, ∀ m' : Mem, ∀ tm' : Mem, "

///|
let cminorgen_change : String = "cminorgen_stack_change(f, m, tm, g, m', tm', bound, tbound)"

///|
fn prove_cminorgen_padding_change() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let args = "∀ f : \{op_injection_type}, ∀ e : Csharpminor_env, ∀ sp : Positive, ∀ ofs : Int, "
  let reach = "cminorgen_is_reachable_from_env(f, e, sp, ofs)"
  let env_ok = "cminorgen_match_env(f, ce, e, sp, lo, hi)"
  let envs = "∀ ce : Cminorgen_compilenv, ∀ lo : Positive, ∀ hi : Positive, "
  lemma("cminorgen_reachable_incr",
    args + "∀ g : \{op_injection_type}, \{reach} → inject_incr(f, g) → cminorgen_is_reachable_from_env(g, e, sp, ofs)",
    seq([rw([thm("cminorgen_is_reachable_from_env"), thm("inject_incr")]), strip, op_meson([])]))
  lemma("cminorgen_reachable_offset",
    (
      #|∀ sz : Int, ∀ ofs : Int, ∀ d : Int,
      #|int_of_num(0) <= ofs - d && ofs - d < sz → d <= ofs && ofs < d + sz
    ), @int.int_arith_tac)
  lemma("cminorgen_padding_out_of_reach",
    args + envs + "∀ m : Mem, \{env_ok} → cminorgen_match_bounds(e, m) → !\{reach} → loc_out_of_reach(f, m, sp, ofs)",
    seq([
      rw([thm("loc_out_of_reach"), thm("cminorgen_match_bounds"), thm("cminorgen_is_reachable_from_env")]),
      strip,
      @tactics.first_assum(h => {
        let inv = @drule.match_mp(thm("cminorgen_me_inv"))(h)
        @tactics.first_assum(mapped => @tactics.strip_assume_tac(@drule.match_mp(inv)(mapped)))
      }),
      op_meson([thm("cminorgen_reachable_offset")]),
    ]))
  def("cminorgen_stack_change",
    cminorgen_change_args + cminorgen_limits + cminorgen_change + (
      #| == (
      #|  inject_incr(f, g) &&
      #|  (∀ b : Positive, ∀ x : Int, ∀ p : Permission,
      #|    plt(b, bound) → mem_perm(m', b, x, Max, p) → mem_perm(m, b, x, Max, p)) &&
      #|  (∀ sp : Positive, ∀ x : Int,
      #|    plt(sp, tbound) → loc_out_of_reach(f, m, sp, x) →
      #|    mem_perm(tm, sp, x, Cur, Freeable) → mem_perm(tm', sp, x, Cur, Freeable)) &&
      #|  (∀ b : Positive, plt(b, bound) → g(b) == f(b)) &&
      #|  (∀ b : Positive, ∀ tb : Positive, ∀ d : Int,
      #|    g(b) == SOME((tb, d)) → plt(tb, tbound) → f(b) == SOME((tb, d))))
    ))
  let pre = cminorgen_change_args + cminorgen_limits + envs + "∀ e : Csharpminor_env, ∀ sp : Positive, ∀ sz : Int, "
  lemma("cminorgen_padding_change",
    pre + cminorgen_change + (
      $| → plt(sp, tbound) → \{env_ok} → cminorgen_match_bounds(e, m) →
      $|cminorgen_padding_freeable(f, e, tm, sp, sz) → cminorgen_padding_freeable(g, e, tm', sp, sz)
    ),
    seq([
      rw([thm("cminorgen_padding_freeable"), thm("cminorgen_stack_change")]), strip,
      @tactics.thenl(@class.asm_cases_tac(@common.tm(
        "cminorgen_is_reachable_from_env((f : \{op_injection_type}), (e : Csharpminor_env), (sp : Positive), (ofs : Int))")),
        @list.List([
          seq([@tactics.disj2_tac, op_meson([thm("cminorgen_reachable_incr")])]),
          seq([@tactics.disj1_tac, @tactics.first_assum(h =>
            op_meson([@drule.match_mp(thm("cminorgen_padding_out_of_reach"))(h)]))]),
        ])),
    ]))
}

///|
fn prove_cminorgen_stack_change() -> Unit raise {
  let args = cminorgen_change_args + cminorgen_limits
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let change = thm("cminorgen_stack_change")
  let trans = thm("Plt_Ple_trans")
  let env = "cminorgen_match_env(f, ce, e, sp, lo, hi)"
  let pre = args + "∀ ce : Cminorgen_compilenv, ∀ e : Csharpminor_env, ∀ sp : Positive, ∀ lo : Positive, ∀ hi : Positive, " +
    cminorgen_change + " → ple(hi, bound) → plt(sp, tbound) → \{env} → "
  lemma("cminorgen_stack_change_narrow",
    args + (
      $|∀ lo : Positive, ∀ sp : Positive, \{cminorgen_change} → ple(lo, bound) → ple(sp, tbound) →
      $|  cminorgen_stack_change(f, m, tm, g, m', tm', lo, sp)
    ), seq([rw([change]), strip, op_meson([trans])]))
  lemma("cminorgen_stack_change_globals",
    args + (
      $|∀ ge : Csharpminor_genv, ∀ hi : Positive, \{cminorgen_change} →
      $|cminorgen_match_globalenvs(ge, f, hi) → ple(hi, tbound) → cminorgen_match_globalenvs(ge, g, hi)
    ),
    seq([
      rw([change]), strip,
      @tactics.first_assum(h => {
        let rule = @drule.match_mp(thm("cminorgen_match_globalenvs_invariant"))(h)
        @tactics.first_assum(inc => seq([@tactics.match_mp_tac(@drule.match_mp(rule)(inc)), strip, op_meson([trans])]))
      }),
    ]))
  lemma("cminorgen_stack_change_env",
    pre + "cminorgen_match_env(g, ce, e, sp, lo, hi)",
    seq([
      rw([change]), strip,
      @tactics.first_assum(h => {
        let low = @drule.match_mp(thm("cminorgen_me_low_high"))(h)
        let rule = @drule.match_mp(thm("cminorgen_match_env_invariant"))(h)
        @tactics.first_assum(inc => {
          let step = @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(@drule.match_mp(rule)(inc))
          seq([@tactics.match_mp_tac(step), strip, op_meson([low, trans])])
        })
      }),
    ]))
  lemma("cminorgen_stack_change_bounds",
    pre + "cminorgen_match_bounds(e, m) → cminorgen_match_bounds(e, m')",
    seq([
      rw([change, thm("cminorgen_match_bounds")]), strip,
      @tactics.first_assum(h => op_meson([@drule.match_mp(thm("cminorgen_me_bounded"))(h), trans])),
    ]))
}

///|
fn prove_cminorgen_callstack_invariant() -> Unit raise {
  let nil = @bool.conjunct1(thm("cminorgen_match_callstack"))
  let cons = thm("cminorgen_match_callstack_cons")
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let cs = "∀ cs : Cminorgen_callstack, ∀ ge : Csharpminor_genv, "
  let args = cs + cminorgen_change_args + cminorgen_limits
  let old = "cminorgen_match_callstack(ge, f, m, tm, cs, bound, tbound)"
  let new_stack = "cminorgen_match_callstack(ge, g, m', tm', cs, bound, tbound)"
  let change = thm("cminorgen_stack_change")
  lemma("cminorgen_stack_change_incr",
    cminorgen_change_args + cminorgen_limits + cminorgen_change + " → inject_incr(f, g)",
    seq([rw([change]), strip]))
  lemma("cminorgen_match_callstack_change",
    args + old + " → " + cminorgen_change + " → " + new_stack,
    seq([
      @tactics.match_mp_tac(thm("cminorgen_callstack_induct")), rw([nil, cons]),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([strip, op_meson([thm("cminorgen_stack_change_globals")])]),
        seq([
          strip, @tactics.first_assum(h => {
            let rule = (name : String) => @drule.match_mp(thm("cminorgen_" + name))(h)
            let incr = rule("stack_change_incr")
            @tactics.first_assum(env => {
              let low = @drule.match_mp(thm("cminorgen_me_low_high"))(env)
              op_meson([
                thm("cminorgen_match_temps_invariant"),
                incr, rule("stack_change_env"), rule("stack_change_bounds"), rule("padding_change"),
                rule("stack_change_narrow"), low, thm("Ple_trans"), thm("Plt_Ple"),
              ])
            })
          }),
        ]),
      ])),
    ]))
  let apply = @tactics.first_assum(h => {
    let rule = @drule.match_mp(thm("cminorgen_match_callstack_change"))(h)
    @tactics.match_mp_tac(rule)
  })
  lemma("cminorgen_match_callstack_invariant",
    args + old + (
      $| → inject_incr(f, g) →
      $|(∀ b : Positive, ∀ x : Int, ∀ p : Permission,
      $|  plt(b, bound) → mem_perm(m', b, x, Max, p) → mem_perm(m, b, x, Max, p)) →
      $|(∀ sp : Positive, ∀ x : Int,
      $|  plt(sp, tbound) → mem_perm(tm, sp, x, Cur, Freeable) → mem_perm(tm', sp, x, Cur, Freeable)) →
      $|(∀ b : Positive, plt(b, bound) → g(b) == f(b)) →
      $|(∀ b : Positive, ∀ tb : Positive, ∀ d : Int,
      $|  g(b) == SOME((tb, d)) → plt(tb, tbound) → f(b) == SOME((tb, d))) →
      $|\{new_stack}
    ),
    seq([strip, apply, rw([change]), strip, op_meson([])]))
  let external = (
    #|mem_unchanged_on(loc_out_of_reach(f, m), tm, tm') →
    #|inject_incr(f, g) → inject_separated(f, g, m, tm) →
    #|(∀ b : Positive, ∀ x : Int, ∀ p : Permission,
    #|  mem_valid_block(m, b) → mem_perm(m', b, x, Max, p) → mem_perm(m, b, x, Max, p)) →
  )
  let next = "mem_nextblock(m), mem_nextblock(tm)"
  lemma("cminorgen_stack_change_external_call",
    cminorgen_change_args + external + "cminorgen_stack_change(f, m, tm, g, m', tm', \{next})",
    seq([
      rw([change]), strip,
      @tactics.first_assum(h => {
        let same = @drule.match_mp(thm("cminorgen_inject_incr_separated_same"))(h)
        let same2 = @drule.match_mp(thm("cminorgen_inject_incr_separated_same'"))(h)
        op_meson([same, same2, thm("mem_perm_unchanged_on"), thm("mem_valid_block")])
      }),
    ]))
  lemma("cminorgen_match_callstack_external_call",
    args + external + old + " → ple(bound, mem_nextblock(m)) → ple(tbound, mem_nextblock(tm)) → " + new_stack,
    seq([
      strip, apply,
      op_meson([thm("cminorgen_stack_change_narrow"), thm("cminorgen_stack_change_external_call")]),
    ]))
}

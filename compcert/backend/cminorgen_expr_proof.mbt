// CompCert v3.18, Cminorgenproof.v, expression preservation.
// See cminorgen.mbt for the license. Collect the three facts needed
// for expression evaluation so induction need not carry the whole stack.

///|
let cminorgen_context : String = "cminorgen_expr_context(ge, tge, f, ce, e, le, m, sp, te, tm)"

///|
let cminorgen_expr_source : String = (
  #|∀ ge : Csharpminor_genv, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem,
)

///|
let cminorgen_expr_target : String = (
  $|∀ tge : Cminor_genv, ∀ f : \{op_injection_type}, ∀ ce : Cminorgen_compilenv,
  $|∀ sp : Positive, ∀ te : Cminor_env, ∀ tm : Mem,
)

///|
fn define_cminorgen_expr_context() -> Unit raise {
  def("cminorgen_expr_context",
    cminorgen_expr_source + cminorgen_expr_target + (
      $|\{cminorgen_context} ==
      $|  (mem_inject(f, m, tm) && cminorgen_match_temps(f, le, te) &&
      $|   (∀ id : Positive, ∀ b : Positive, csharpminor_eval_var_addr(ge, e, id, b) →
      $|     (∃ tv : Val, cminor_eval_expr(tge, Vptr(sp, integers_zero), te, tm, cminorgen_var_addr(ce, id), tv) &&
      $|       val_inject(f, Vptr(b, integers_zero), tv))))
    ))
  let args = "∀ p : Csharpminor_program, ∀ tp : Cminor_program, ∀ f : \{op_injection_type}, ∀ m : Mem, ∀ tm : Mem, "
  lemma("cminorgen_expr_context_intro",
    args + cminorgen_frame_args + "∀ cs : Cminorgen_callstack, " + cminorgen_limits + (
      $|cminorgen_match_prog(p, tp) → mem_inject(f, m, tm) →
      $|cminorgen_match_callstack(genv_globalenv(p), f, m, tm, CONS(\{cminorgen_frame_term}, cs), bound, tbound) →
      $|cminorgen_expr_context(genv_globalenv(p), genv_globalenv(tp), f, ce, e, le, m, sp, te, tm)
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), cminorgen_intros(3, h => {
        let fields = @bool.conjuncts_rule(@simp.rewrite_rule(@list.List([thm("cminorgen_match_callstack_cons")]))(h[2])).to_array()
        let vars = cminorgen_apply("cminorgen_me_vars", [fields[3]])
        let symbols = cminorgen_apply("cminorgen_symbols_preserved", [h[0]])
        let globals = cminorgen_apply("cminorgen_match_callstack_match_globalenvs", [h[2]])
        @tactics.choose_then(gl => {
          let preserved = cminorgen_apply("cminorgen_inj_preserves_globals", [gl])
          let addr = cminorgen_apply("cminorgen_var_addr_correct", [symbols, preserved])
          seq([
            rw([thm("cminorgen_expr_context"), h[1], fields[2]]),
            @tactics.repeat_tac(@tactics.strip_tac), op_meson([vars, addr]),
          ])
        })(globals)
      }),
    ]))
}

///|
/// Invert a successful chain of Errors.bind, retaining each intermediate
/// translation and the equation for the final result.
fn cminorgen_binds(
  count : Int,
  tr : @kernel.Thm,
  finish : (Array[@kernel.Thm], @kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  fn loop_binds(xs : Array[@kernel.Thm], eq : @kernel.Thm) -> @tactics.Tactic raise {
    if xs.length() == count {
      finish(xs, eq)
    } else {
      @tactics.choose_then(h => {
        let (first, rest) = @bool.conj_pair(h)
        let next = @equal.conv_rule(@equal.depth_conv(@equal.beta_conv), rest)
        seq([@tactics.assume_tac(first), loop_binds(xs + [first], next)])
      })(cminorgen_apply("bind_inversion", [eq]))
    }
  }
  loop_binds([], tr)
}

///|
fn cminorgen_eval_injected(
  ih : @kernel.Thm,
  ctx : @kernel.Thm,
  translated : @kernel.Thm,
  finish : (@kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  @tactics.choose_then(pair => {
    let (ev, inj) = @bool.conj_pair(pair)
    seq([@tactics.assume_tac(pair), finish(ev, inj)])
  })(@drule.match_mp(@drule.match_mp(ih)(ctx))(translated))
}

///|
fn prove_cminorgen_transl_expr() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let tr = thm("cminorgen_transl_expr")
  let ctx = thm("cminorgen_expr_context")
  let ok = @ind_types.injectivity("res")
  let rules = @bool.conjuncts_rule(thm("cminor_eval_expr_rules")).to_array()
  let base = seq([rw([tr, ok, ctx, thm("cminorgen_match_temps")]), strip, subst_vars()])
  fn compound(rule : Int) -> @tactics.Tactic {
    let arity = if rule == 3 { 2 } else { 1 }
    seq([
      gens, @tactics.disch_then(ih => {
        let h = @bool.conjuncts_rule(ih).to_array()
        seq([gens, rw([tr]), cminorgen_intros(2, pre => {
          let mem = @bool.conjunct1(@simp.rewrite_rule(@list.List([ctx]))(pre[0]))
          cminorgen_binds(arity, pre[1], (xs, res) => {
            let eq = @simp.rewrite_rule(@list.List([ok]))(res)
            fn result(evals : Array[@kernel.Thm], lifted : @kernel.Thm) -> @tactics.Tactic raise {
              @tactics.choose_then(out => {
                let (op, inj) = @bool.conj_pair(out)
                let proof = if evals.length() == 1 { op } else { @bool.conj(evals[1], op) }
                let ev = @drule.match_mp(rules[rule])(@bool.conj(evals[0], proof))
                seq([
                  rw([@equal.sym(eq)]), @tactics.exists_tac(@kernel.rand(@kernel.concl(inj))),
                  @tactics.accept_tac(@bool.conj(ev, inj)),
                ])
              })(lifted)
            }
            cminorgen_eval_injected(h[0], pre[0], xs[0], (ev, inj) => {
              match rule {
                2 => result([ev], cminorgen_apply("cminorgen_eval_unop_compat", [h[1], inj]))
                3 => cminorgen_eval_injected(h[1], pre[0], xs[1], (ev2, inj2) => {
                  let lifted = cminorgen_apply("cminorgen_eval_binop_compat", [h[2], inj, inj2, mem])
                  result([ev, ev2], lifted)
                })
                _ => result([ev], cminorgen_apply("mem_loadv_inject", [mem, h[1], inj]))
              }
            })
          })
        })])
      }),
    ])
  }
  lemma("cminorgen_transl_expr_correct",
    cminorgen_expr_source + "∀ a : Csharpminor_expr, ∀ v : Val, csharpminor_eval_expr(ge, e, le, m, a, v) → (" +
    cminorgen_expr_target + (
      $|∀ ta : Cminor_expr, \{cminorgen_context} → cminorgen_transl_expr(ce, a) == OK(ta) →
      $|  (∃ tv : Val, cminor_eval_expr(tge, Vptr(sp, integers_zero), te, tm, ta, tv) && val_inject(f, v, tv)))
    ),
    seq([
      @tactics.match_mp_tac(thm("csharpminor_eval_expr_induct")),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
        stage("temp", seq([base, op_meson([rules[0]])])),
        stage("address", seq([base, op_meson([])])),
        stage("constant", seq([base, op_meson([rules[1], thm("cminorgen_transl_constant_correct")])])),
        stage("unop", compound(2)), stage("binop", compound(3)), stage("load", compound(4)),
      ])),
    ]))
}

///|
fn prove_cminorgen_transl_exprlist() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let tr = thm("cminorgen_transl_exprlist")
  let ok = @ind_types.injectivity("res")
  let (nil, cons) = @bool.conj_pair(thm("cminor_eval_exprlist_rules"))
  let empty = seq([
    rw([tr, ok]), @tactics.repeat_tac(@tactics.strip_tac), subst_vars(),
    @tactics.exists_tac(@common.tm("(NIL : List[Val])")), rw([nil, thm("val_inject_list_nil")]),
  ])
  let step = seq([
    gens, @tactics.disch_then(h => {
      let (head, ih) = @bool.conj_pair(h)
      let first = cminorgen_apply("cminorgen_transl_expr_correct", [head])
      seq([gens, rw([tr]), cminorgen_intros(2, pre =>
        cminorgen_binds(2, pre[1], (xs, res) => {
          let eq = @simp.rewrite_rule(@list.List([ok]))(res)
          cminorgen_eval_injected(first, pre[0], xs[0], (ev, inj) =>
            cminorgen_eval_injected(ih, pre[0], xs[1], (tail, rest) => {
              let eval = @drule.match_mp(cons)(@bool.conj(ev, tail))
              seq([
                rw([@equal.sym(eq)]), @tactics.exists_tac(@kernel.rand(@kernel.concl(eval))),
                rw([eval, thm("val_inject_list_cons"), inj, rest]),
              ])
            }))
        }))])
    }),
  ])
  lemma("cminorgen_transl_exprlist_correct",
    cminorgen_expr_source + "∀ a : List[Csharpminor_expr], ∀ v : List[Val], csharpminor_eval_exprlist(ge, e, le, m, a, v) → (" +
    cminorgen_expr_target + (
      $|∀ ta : List[Cminor_expr], \{cminorgen_context} → cminorgen_transl_exprlist(ce, a) == OK(ta) →
      $|  (∃ tv : List[Val], cminor_eval_exprlist(tge, Vptr(sp, integers_zero), te, tm, ta, tv) && val_inject_list(f, v, tv)))
    ),
    seq([
      @tactics.match_mp_tac(thm("csharpminor_eval_exprlist_induct")),
      @tactics.thenl(@tactics.conj_tac, @list.List([empty, step])),
    ]))
}

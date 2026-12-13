// CompCert v3.18, backend/RTLgenproof.v. See rtlgen.mbt for the license.
// The expression induction needs symbol and external-function preservation
// between global environments and equivalence of their symbol environments.

///|
let rtlgen_tge : String = "Genv[Fundef[Rtl_function], Unit]"

///|
fn define_rtlgen_expr_semantics() -> Unit raise {
  def("rtlgen_expr_genvs", (
    $|∀ ge : Cminorsel_genv, ∀ tge : \{rtlgen_tge},
    #|rtlgen_expr_genvs(ge, tge) ==
    #|  ((∀ id : Positive, genv_find_symbol(tge, id) == genv_find_symbol(ge, id)) &&
    #|   (∀ b : Positive, ∀ ef : External_function, genv_find_funct_ptr(ge, b) == SOME(External(ef)) →
    #|     genv_find_funct_ptr(tge, b) == SOME(External(ef))) &&
    #|   senv_equiv(genv_to_senv(ge), genv_to_senv(tge)))
  ))
  let context = "∀ tge : \{rtlgen_tge}, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ le : Cminorsel_letenv, "
  let state = (
    #|∀ tm : Mem, ∀ cs : List[Rtl_stackframe], ∀ f : Rtl_function,
    $|\{rtlgen_tr_prefix}∀ ns : Positive,
  )
  let start = "State(cs, f, sp, ns, rs, tm)"
  let run = "smallstep_star(rtl_step, tge, \{start}, e0, State(cs, f, sp, nd, rs', tm'))"
  let input = "rtlgen_match_env(map, e, le, rs) → mem_extends(m, tm) → "
  let result = "(∃ rs' : \{rtlgen_rs}, ∃ tm' : Mem, "
  let keep = "(∀ r : Positive, MEM(r, pr) → pmap_get(r, rs') == pmap_get(r, rs)) && mem_extends(m, tm'))"
  def("rtlgen_transl_expr_prop", context + (
    #|∀ a : Cminorsel_expr, ∀ v : Val, rtlgen_transl_expr_prop(tge, sp, e, m, le, a, v) ==
    $| (\{state}∀ nd : Positive, ∀ rd : Positive, ∀ rs : \{rtlgen_rs}, ∀ dst : Option[Positive],
    #|  rtlgen_map_wf(map) → rtlgen_tr_expr(rtl_fn_code(f), map, pr, a, ns, nd, rd, dst) →
    $|  \{input}\{result}\{run} &&
    #|    rtlgen_match_env(map, cminor_set_optvar(dst, v, e), le, rs') &&
    $|    val_lessdef(v, pmap_get(rd, rs')) && \{keep})
  ))
  def("rtlgen_transl_exprlist_prop", context + (
    #|∀ al : Cminorsel_exprlist, ∀ vl : List[Val], rtlgen_transl_exprlist_prop(tge, sp, e, m, le, al, vl) ==
    $| (\{state}∀ nd : Positive, ∀ rl : List[Positive], ∀ rs : \{rtlgen_rs},
    #|  rtlgen_map_wf(map) → rtlgen_tr_exprlist(rtl_fn_code(f), map, pr, al, ns, nd, rl) →
    $|  \{input}\{result}\{run} && rtlgen_match_env(map, e, le, rs') &&
    $|    val_lessdef_list(vl, MAP((r : Positive) => pmap_get(r, rs'), rl)) && \{keep})
  ))
  def("rtlgen_transl_condexpr_prop", context + (
    #|∀ a : Cminorsel_condexpr, ∀ v : Bool, rtlgen_transl_condexpr_prop(tge, sp, e, m, le, a, v) ==
    $| (\{state}∀ ntrue : Positive, ∀ nfalse : Positive, ∀ rs : \{rtlgen_rs},
    #|  rtlgen_map_wf(map) → rtlgen_tr_condition(rtl_fn_code(f), map, pr, a, ns, ntrue, nfalse) →
    $|  \{input}\{result}
    $|    smallstep_plus(rtl_step, tge, \{start}, e0, State(cs, f, sp, (if v { ntrue } else { nfalse }), rs', tm')) &&
    $|    rtlgen_match_env(map, e, le, rs') && \{keep})
  ))
}

///|
fn rtlgen_expr_diagram() -> String {
  let clause = (kind : String, ty : String) =>
    "(\{cminorsel_eval_context}∀ a : Cminorsel_\{kind}, ∀ v : \{ty}, " +
    "cminorsel_eval_\{kind}(ge, sp, e, m, le, a, v) → " +
    "(∀ tge : \{rtlgen_tge}, rtlgen_expr_genvs(ge, tge) → rtlgen_transl_\{kind}_prop(tge, sp, e, m, le, a, v)))"
  [clause("expr", "Val"), clause("exprlist", "List[Val]"), clause("condexpr", "Bool")].join(" && ")
}

///|
/// Open the translation rule after introducing the induction hypotheses.
/// Keep the move rule's two alternative destinations together.
fn rtlgen_expr_cases() -> @tactics.Tactic raise {
  let cases = @bool.conjuncts_rule(thm("rtlgen_tr_expr_cases")).to_array()
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let intro = (kind : String, n : Int) => {
    let name = "cminorsel_" + kind
    let rel = ["rtlgen_tr_expr", "rtlgen_tr_exprlist", "rtlgen_tr_condition"][n]
    seq([
      strip,
      g => {
        let ge = cminorgen_fact(g, "rtlgen_expr_genvs")
        @tactics.repeat_tac(@tactics.first_x_assum(ih =>
          @tactics.assume_tac(@drule.match_mp(ih)(ge))))(g)
      },
      rw([thm("rtlgen_transl_" + kind + "_prop")]), strip,
      @tactics.first_x_assum(h => {
        let (head, _) = @basics.strip_comb(@kernel.concl(h))
        guard head is Const(id, _) && id == rel else { raise Failure("expected " + rel) }
        let exploded = @simp.once_rewrite_rule(@list.List([cases[n]]))(h)
        let reduced = @simp.rewrite_rule(@list.List([
          @ind_types.injectivity(name), @ind_types.distinctness(name),
        ]))(exploded)
        fn expose(fact : @kernel.Thm) -> @tactics.Tactic raise {
          if @basics.is_exists(@kernel.concl(fact)) {
            @tactics.choose_then(expose)(fact)
          } else {
            seq(@bool.conjuncts_rule(fact).to_array().map(@tactics.assume_tac))
          }
        }
        seq([expose(reduced), subst_vars()])
      }),
    ])
  }
  let expr = intro("expr", 0)
  let args = intro("exprlist", 1)
  let cond = intro("condexpr", 2)
  seq([
    @tactics.match_mp_tac(thm("cminorsel_eval_expr_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
      expr, expr, expr, expr, expr, expr, expr, expr, args, args, cond, cond, cond,
    ])),
  ])
}

///|
/// The stack is unchanged throughout all expression executions.
fn rtlgen_expr_start(g : @tactics.Goal) -> Array[@kernel.Term] raise {
  let (_, body) = @basics.dest_exists(@basics.dest_exists(g.1).1)
  let run = @basics.strip_comb(@basics.dest_conj(body).0).1
  @basics.strip_comb(run.unsafe_nth(2)).1.to_array()
}

///|
/// Instantiate a recursive execution on the chosen graph fragment.
/// Return its execution, environment, optional result, protected registers
/// and memory extension to the enclosing case.
fn rtlgen_expr_run(
  g : @tactics.Goal, kind : String, ih : @kernel.Thm, wf : @kernel.Thm,
  tr : @kernel.Thm, env : @kernel.Thm, ext : @kernel.Thm,
  finish : (Array[@kernel.Thm]) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  let args = @basics.strip_comb(@kernel.concl(tr)).1.to_array()
  let cs = rtlgen_expr_start(g)[0]
  let rs = @kernel.rand(@kernel.concl(env))
  let tm = @kernel.rand(@kernel.concl(ext))
  let params = [tm, cs, @kernel.rand(args[0]), args[1], args[2], args[4], args[5], args[6], rs]
  if kind == "expr" { params.push(args[7]) }
  let prop = thm("rtlgen_transl_" + kind + "_prop")
  let run = @bool.specl(@list.List(params), @simp.rewrite_rule(@list.List([prop]))(ih))
  let result = @bool.mp(@bool.mp(@bool.mp(@bool.mp(run, wf), tr), env), ext)
  @tactics.choose_then(h => @tactics.choose_then(facts => {
    let fields = @bool.conjuncts_rule(facts).to_array()
    fields[1] = @simp.rewrite_rule(@list.List([thm("cminor_set_optvar")]))(fields[1])
    finish(fields)
  })(h))(result)
}

///|
/// The CminorSel induction has one case per evaluation constructor.
fn prove_rtlgen_expr_semantics() -> Unit raise {
  prove_rtlgen_builtin_args_trivial()
  let variable = rtlgen_expr_variable
  let instr = rtlgen_expr_instruction
  let flow = rtlgen_expr_flow
  lemma("rtlgen_transl_expr_mutual", rtlgen_expr_diagram(),
    @tactics.thenl(rtlgen_expr_cases(), @list.List([
      stage("Evar", variable(0)), stage("Eop", instr(1)), stage("Eload", instr(2)),
      stage("Econdition", flow(3)), stage("Elet", flow(4)), stage("Eletvar", variable(5)),
      stage("Ebuiltin", instr(6)), stage("Eexternal", instr(7)),
      stage("Enil", flow(8)), stage("Econs", flow(9)),
      stage("CEcond", flow(10)), stage("CEcondition", flow(11)), stage("CElet", flow(12)),
    ])))
  let parts = @bool.conjuncts_rule(thm("rtlgen_transl_expr_mutual")).to_array()
  for i, kind in ["expr", "exprlist", "condexpr"] {
    record("rtlgen_transl_" + kind + "_correct", parts[i], "lemma")
  }
}

// CompCert v3.18, backend/Allocproof.v. See allocation.mbt for the
// license. Induct over syntax and invert the source evaluation. All
// non-register leaves check exact equality of the target operand.

///|
let allocation_builtin_ctx : String =
  "∀ env : \{cmty_te}, ∀ ge : Senv, ∀ sp : Val, ∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, ∀ m : Mem, "

///|
let allocation_builtin_eqs : String = "∀ e : Allocation_eqs, ∀ e' : Allocation_eqs, "

///|
let allocation_builtin_vars : String = "(r : Positive) => pmap_get(r, rs)"

///|
fn prove_allocation_builtin_arg() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let opt = [@ind_types.distinctness("option"), @ind_types.injectivity("option")]
  lemma("allocation_bind_equations_ok", (
    #|∀ x : Option[Allocation_eqs], ∀ k : (Allocation_eqs) -> Option[Allocation_eqs], ∀ e' : Allocation_eqs,
    #|(allocation_bind_equations(x, k) == SOME(e')) ==
    #|  (∃ e : Allocation_eqs, x == SOME(e) && k(e) == SOME(e'))
  ), seq([gens, cases_on("x", "Option[Allocation_eqs]", "option"), rw([thm("allocation_bind_equations")] + opt), op_meson([])]))
  let check = @tactics.prove(@common.tm("∀ ok : Bool, " + allocation_builtin_eqs +
    "((if ok { SOME(e) } else { NONE }) == SOME(e')) == (ok && e == e')"),
    seq([gens, @class.cond_cases_tac, rw(opt)]))
  let src = "∀ a : Builtin_arg[Positive], "
  let dst = "∀ b : Builtin_arg[Loc], "
  let ok = "allocation_add_equations_builtin_arg(env, a, b, e) == SOME(e') → allocation_satisf(rs, ls, e') → "
  let rules = @bool.conjuncts_rule(thm("eval_builtin_arg_rules")).to_array()
  let fixed = (n : Int) => @tactics.every(@list.List(Array::make(n, @tactics.gen_tac)))
  let equality = [@ind_types.distinctness("builtin_arg"), @ind_types.injectivity("builtin_arg")]
  let invert = @tactics.disch_then(h =>
    @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List(equality))(
      @simp.once_rewrite_rule(@list.List([thm("eval_builtin_arg_cases")]))(h))))
  let split = cases_on("b", "Builtin_arg[Loc]", "builtin_arg")
  let reduce = rw([thm("allocation_add_equations_builtin_arg"), thm("allocation_bind_equations_ok"), check] + opt)
  let induct = (eval : Bool) => @tactics.thenl(
    seq([@tactics.match_mp_tac(thm("builtin_arg_induct")), @tactics.repeat_tac(@tactics.conj_tac)]),
    @list.List(rules.mapi((i, rule) => {
      let binary = i >= 9
      let branch = [
        gens, if binary { @tactics.strip_tac } else { @tactics.all_tac }, gens,
      ]
      let prepare = if eval { branch + [invert, subst_vars(), gens] } else { branch }
      let prelude = seq(prepare + [
        if binary || i == 0 { split } else { @tactics.all_tac }, reduce, strip, subst_vars(),
      ])
      if !eval {
        seq([prelude, op_meson([thm("allocation_add_equation_satisf")])])
      } else if i == 0 {
        seq([prelude, @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([
          thm("allocation_add_equation_spec"), thm("allocation_sel_val"), thm("allocation_ekind"),
          thm("allocation_ereg"), thm("allocation_eloc"),
        ]))), op_meson([rule])])
      } else if !binary {
        seq([prelude, op_meson([rule, @bool.conjunct1(thm("val_lessdef_rules"))])])
      } else {
        let ptr = thm("archi_ptr64")
        let intro = @simp.rewrite_rule(@list.List([ptr]))(rule)
        let less = thm(if i == 9 { "longofwords_lessdef" } else { "addl_lessdef" })
        seq([prelude, rw([ptr]), op_meson([intro, less, thm("allocation_add_equations_builtin_arg_satisf")])])
      }
    })),
  )
  lemma("allocation_add_equations_builtin_arg_satisf",
    "∀ env : \{cmty_te}, ∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, " + src + dst + allocation_builtin_eqs +
    ok + "allocation_satisf(rs, ls, e)", seq([fixed(3), induct(false)]))
  lemma("allocation_add_equations_builtin_arg_lessdef", allocation_builtin_ctx + src +
    "∀ v : Val, eval_builtin_arg(ge, \{allocation_builtin_vars}, sp, m, a, v) → (" +
    allocation_builtin_eqs + dst + ok + (
      #|rtltyping_wt_regset(env, rs) → (∃ v' : Val, eval_builtin_arg(ge, ls, sp, m, b, v') && val_lessdef(v, v')))
    ), seq([fixed(6), induct(true)]))
}

///|
// Ordinary lists must match position by position. A debug list may
// instead skip a source head when matching that operand failed.
fn prove_allocation_builtin_lists() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let fixed = (n : Int) => @tactics.every(@list.List(Array::make(n, @tactics.gen_tac)))
  let opt = [@ind_types.distinctness("option"), @ind_types.injectivity("option"), @ind_types.distinctness("list")]
  let scan = thm("allocation_scan_builtin_args")
  let src = "∀ al : List[Builtin_arg[Positive]], "
  let dst = "∀ bl : List[Builtin_arg[Loc]], "
  let env = "∀ env : \{cmty_te}, "
  let head = "allocation_add_equations_builtin_arg(env, a, b, e)"
  lemma("allocation_scan_builtin_args_ok", "∀ d : Bool, " + env +
    "∀ a : Builtin_arg[Positive], " + src + "∀ b : Builtin_arg[Loc], " + dst + allocation_builtin_eqs + (
      #|(allocation_scan_builtin_args(d, env, CONS(a, al), CONS(b, bl), e) == SOME(e')) ==
      $|  ((∃ e1 : Allocation_eqs, \{head} == SOME(e1) && allocation_scan_builtin_args(d, env, al, bl, e1) == SOME(e')) ||
      $|   (d && \{head} == NONE && allocation_scan_builtin_args(d, env, al, CONS(b, bl), e) == SOME(e')))
    ), seq([
      gens, kildall_split("allocation_add_equations_builtin_arg((env : \{cmty_te}), (a : Builtin_arg[Positive]), " +
        "(b : Builtin_arg[Loc]), (e : Allocation_eqs))", "option"),
      @simp.asm_rewrite_tac(@list.List([scan] + opt)), @tactics.try_tac(@class.cond_cases_tac),
      rw(opt), op_meson([]),
    ]))
  let success = thm("allocation_scan_builtin_args_ok")
  let eval = thm("eval_builtin_args")
  let refl = @bool.conjunct1(thm("val_lessdef_rules"))
  let transport = @tactics.prove(@common.tm((
    #|∀ ge : Senv, ∀ ls : Ltl_locset, ∀ sp : Val, ∀ m : Mem, ∀ tm : Mem, ∀ a : Builtin_arg[Loc], ∀ v : Val,
    #|eval_builtin_arg(ge, ls, sp, m, a, v) → mem_extends(m, tm) →
    #|  (∃ v' : Val, eval_builtin_arg(ge, ls, sp, tm, a, v') && val_lessdef(v, v'))
  )), seq([gens, @tactics.disch_tac, @tactics.disch_tac, op_meson([refl, thm("eval_builtin_arg_lessdef")])]))
  let list_rules = @bool.ispec(@common.tm(
    "eval_builtin_arg((ge : Senv), (ls : Ltl_locset), (sp : Val), (tm : Mem))"), @bool.conjunct2(thm("list_forall2_rules")))
  let less = @bool.conjunct2(thm("val_lessdef_list_rules"))
  let split = cases_on("bl", "List[Builtin_arg[Loc]]", "list")
  let simplify = seq([rw([success]), rw([scan, thm("list_forall2_nil_l"), thm("val_lessdef_list_nil")] + opt), strip, subst_vars()])
  let step = seq([gens, split, simplify])
  for (kind, end_name, extra) in [
    ("builtin", "lessdef", " && val_lessdef_list(vl, vl')"), ("debug", "eval", ""),
  ] {
    let name = "allocation_add_equations_" + kind + "_args"
    let ok = dst + allocation_builtin_eqs + "\{name}(env, al, bl, e) == SOME(e') → allocation_satisf(rs, ls, e') → "
    lemma(name + "_satisf", env + "∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, " + src + ok +
      "allocation_satisf(rs, ls, e)", seq([
        rw([thm(name)]), fixed(3), @lists.list_induct_tac, step,
        op_meson([thm("allocation_add_equations_builtin_arg_satisf")]),
      ]))
    let sat = @simp.rewrite_rule(@list.List([thm(name)]))(thm(name + "_satisf"))
    // If the source head was skipped the induction hypothesis
    // already supplies the desired list. Otherwise first evaluate
    // the target head, then transport it to the extended memory.
    let cons : @tactics.Tactic = g => {
      let check = cminorgen_fact(g, "allocation_scan_builtin_args")
      let added = cminorgen_fact(g, "allocation_add_equations_builtin_arg")
      let held = cminorgen_fact(g, "allocation_satisf")
      let wt = cminorgen_fact(g, "rtltyping_wt_regset")
      let ext = cminorgen_fact(g, "mem_extends")
      let tail = @tactics.first_assum(ih => @tactics.mp_tac(rtlgen_apply(ih, [check, held, wt, ext])))
      if @kernel.rand(@kernel.concl(added)) == @common.tm("(NONE : Option[Allocation_eqs])") {
        seq([tail, rw([])])(g)
      } else {
        let before = rtlgen_apply(sat, [check, held])
        let head = cminorgen_apply("allocation_add_equations_builtin_arg_lessdef", [
          cminorgen_fact(g, "eval_builtin_arg"), added, before, wt,
        ])
        @tactics.choose_then(pair => {
          let (ev, ld) = @bool.conj_pair(pair)
          let next = rtlgen_apply(transport, [ev, ext])
          seq([tail, @meson.meson_tac(@list.List([next, ld, list_rules, less, thm("lessdef_trans")]))])
        })(head)(g)
      }
    }
    let empty = seq([@tactics.exists_tac(@common.tm("(NIL : List[Val])")), rw([]), @tactics.no_tac])
    lemma(name + "_" + end_name, allocation_builtin_ctx + "∀ tm : Mem, " + src +
      "∀ vl : List[Val], eval_builtin_args(ge, \{allocation_builtin_vars}, sp, m, al, vl) → (" + ok +
      "rtltyping_wt_regset(env, rs) → mem_extends(m, tm) → " +
      "(∃ vl' : List[Val], eval_builtin_args(ge, ls, sp, tm, bl, vl')\{extra}))", seq([
        rw([thm(name), eval]), fixed(7), @tactics.match_mp_tac(thm("list_forall2_induct_at")),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([step, op_meson([])]),
          seq([gens, @tactics.strip_tac, step, @tactics.first(@list.List([empty, cons]))]),
        ])),
      ]))
  }
}

///|
// A regular external call uses the argument-wise lessdef result.
// EF_debug may discard operands. Its semantics accepts any evaluated
// list, produces Vundef, leaves memory intact and emits an empty trace.
fn prove_allocation_builtin() -> Unit raise {
  prove_allocation_builtin_arg()
  prove_allocation_builtin_lists()
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = "∀ ef : External_function, ∀ env : \{cmty_te}, " +
    "∀ al : List[Builtin_arg[Positive]], ∀ bl : List[Builtin_arg[Loc]], " + allocation_builtin_eqs
  let success = "allocation_add_equations_builtin(ef, env, al, bl, e) == SOME(e') → "
  let dispatch = @tactics.prove(@common.tm(ctx + success + (
    #|allocation_add_equations_builtin_args(env, al, bl, e) == SOME(e') ||
    #|  (allocation_add_equations_debug_args(env, al, bl, e) == SOME(e') &&
    #|    (∃ kind : Positive, ∃ id : Positive, ∃ tys : List[Typ], ef == EF_debug(kind, id, tys)))
  )), seq([
    gens, cases_on("ef", "External_function", "external_function"),
    rw([thm("allocation_add_equations_builtin")]), op_meson([]),
  ]))
  lemma("allocation_add_equations_builtin_eval", ctx + (
    $|∀ m : Mem, ∀ tm : Mem, ∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, ∀ ge : Senv,
    #|∀ sp : Val, ∀ vl : List[Val], ∀ t : List[Event], ∀ v : Val, ∀ m2 : Mem,
    $|rtltyping_wt_regset(env, rs) → \{success}
    #|mem_extends(m, tm) → allocation_satisf(rs, ls, e') →
    $|eval_builtin_args(ge, \{allocation_builtin_vars}, sp, m, al, vl) → external_call(ef, ge, vl, m, t, v, m2) →
    #|  allocation_satisf(rs, ls, e) &&
    #|  (∃ vl' : List[Val], ∃ v' : Val, ∃ tm2 : Mem, eval_builtin_args(ge, ls, sp, tm, bl, vl') &&
    #|    external_call(ef, ge, vl', tm, t, v', tm2) && val_lessdef(v, v') && mem_extends(m2, tm2))
  ), seq([
    gens, cminorgen_intros(6, h => @tactics.disj_cases_then2(
      check => {
        let sat = cminorgen_apply("allocation_add_equations_builtin_args_satisf", [check, h[3]])
        let args = cminorgen_apply("allocation_add_equations_builtin_args_lessdef", [h[4], check, h[3], h[0], h[2]])
        @tactics.choose_then(pair => {
          let (ev, less) = @bool.conj_pair(pair)
          let call = cminorgen_apply("external_call_mem_extends", [h[5], h[2], less])
          seq([rw([sat]), @tactics.exists_tac(@kernel.rand(@kernel.concl(ev))), rw([ev]), op_meson([call])])
        })(args)
      },
      debug => {
        let (check, kind) = @bool.conj_pair(debug)
        let sat = cminorgen_apply("allocation_add_equations_debug_args_satisf", [check, h[3]])
        let args = cminorgen_apply("allocation_add_equations_debug_args_eval", [h[4], check, h[3], h[0], h[2]])
        seq([
          @tactics.mp_tac(h[5]), @tactics.strip_assume_tac(kind), subst_vars(),
          rw([sat, thm("external_call"), thm("extcall_debug_sem_cases")]),
          @tactics.strip_tac, subst_vars(), rw([thm("val_lessdef_rules")]), op_meson([args, h[2]]),
        ])
      },
    )(@drule.match_mp(dispatch)(h[1]))),
  ]))
}

// CompCert v3.18, backend/RTLgenspec.v. See rtlgen.mbt for the license.
// One induction covers both ordinary expressions and assignments.
// The destination condition distinguishes borrowing an existing register
// from writing to a temporary or a named local.

///|
let rtlgen_expr_success : String = (
  #|∀ a : Cminorsel_expr, ∀ m : Rtlgen_mapping, ∀ rd : Positive, ∀ nd : Positive,
  #|∀ s : Rtlgen_state, ∀ ns : Positive, ∀ t : Rtlgen_state,
)

///|
let rtlgen_expr_input : String = (
  #|rtlgen_transl_expr(m, a, rd, nd, s) == OK((ns, t)) → rtlgen_st_wf(s) → rtlgen_map_valid(m, s) →
)

///|
fn rtlgen_expr_specs() -> Array[String] {
  let pr = "∀ pr : List[Positive], "
  let states = "∀ s : Rtlgen_state, ∀ ns : Positive, ∀ t : Rtlgen_state, " + pr
  [
    rtlgen_expr_success + pr + "∀ dst : Option[Positive], " + rtlgen_expr_input + (
      #|rtlgen_dest_ok(m, pr, a, rd, dst) → rtlgen_regs_valid(pr, s) → rtlgen_reg_valid(rd, s) →
      #|rtlgen_tr_expr(rtlgen_st_code(t), m, pr, a, ns, nd, rd, dst)
    ),
    (
      #|∀ a : Cminorsel_exprlist, ∀ m : Rtlgen_mapping, ∀ rl : List[Positive], ∀ nd : Positive,
    ) + states + (
      #|rtlgen_transl_exprlist(m, a, rl, nd, s) == OK((ns, t)) → rtlgen_st_wf(s) → rtlgen_map_valid(m, s) →
      #|rtlgen_target_regs_ok(m, pr, a, rl) → rtlgen_regs_valid(pr, s) → rtlgen_regs_valid(rl, s) →
      #|rtlgen_tr_exprlist(rtlgen_st_code(t), m, pr, a, ns, nd, rl)
    ),
    (
      #|∀ a : Cminorsel_condexpr, ∀ m : Rtlgen_mapping, ∀ nt : Positive, ∀ nf : Positive,
    ) + states + (
      #|rtlgen_transl_condexpr(m, a, nt, nf, s) == OK((ns, t)) → rtlgen_st_wf(s) → rtlgen_map_valid(m, s) →
      #|rtlgen_regs_valid(pr, s) → rtlgen_tr_condition(rtlgen_st_code(t), m, pr, a, ns, nt, nf)
    ),
  ]
}

///|
// Recover the argument of a recursive call after inverting its bind.
fn rtlgen_expr_arg(run : @kernel.Thm) -> @kernel.Term raise {
  let (op, _) = @kernel.dest_eq(@kernel.concl(run))
  @basics.strip_comb(op).1.unsafe_nth(1)
}

///|
// The intermediate graphs grow in bind order. The inductive relation
// for each early fragment must be lifted to the final graph.
fn rtlgen_expr_fragment(
  i : Int,
  ih : Array[@kernel.Thm],
  hs : Array[@kernel.Thm],
  runs : Array[@kernel.Thm],
  wf : Array[@kernel.Thm],
  inc : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let expr = "rtlgen_tr_expr"
  let args = "rtlgen_tr_exprlist"
  let cond = "rtlgen_tr_condition"
  let (rel, index) = if i < 8 { (expr, i) } else if i < 10 { (args, i - 8) } else { (cond, i - 10) }
  let intro = (facts : Array[@kernel.Thm]) => cminorgen_constructor(rel, index, facts)
  let map = hs[2]
  let pr = if i < 10 { hs[4] } else { hs[3] }
  let write = () => @simp.rewrite_rule(@list.List([thm("rtlgen_dest_ok")]))(hs[3])
  let combine = (a : @kernel.Thm, b : @kernel.Thm) => cminorgen_apply("rtlgen_state_incr_trans", [a, b])
  let lift = (name : String, growth : @kernel.Thm, fact : @kernel.Thm) =>
    cminorgen_apply("rtlgen_" + name + "_incr", [growth, fact])
  let more = (growth : @kernel.Thm) => lift("map_valid", growth, map)
  let keep = (growth : @kernel.Thm) => lift("regs_valid", growth, pr)
  let fragment = (growth : @kernel.Thm, fact : @kernel.Thm) => cminorgen_apply(rel + "_incr", [growth, fact])
  match i {
    0 | 5 => {
      let name = if i == 0 { "var" } else { "letvar" }
      let found = @bool.conjunct2(cminorgen_apply("rtlgen_find_" + name + "_inv", [runs[0]]))
      let dest = cminorgen_apply("rtlgen_dest_" + name, [hs[3], found])
      intro([found, dest, cminorgen_apply("rtlgen_add_move_charact", [runs[1]])])
    }
    1 | 2 | 6 | 7 | 10 => {
      let target = cminorgen_apply("rtlgen_alloc_regs_target_ok", [map, pr, runs[0]])
      let valid = cminorgen_apply("rtlgen_alloc_regs_valid", [map, runs[0]])
      let at = cminorgen_apply("rtlgen_add_instr_at", [runs[1]])
      let emitted = lift("instr_at", inc[2], at)
      let both = combine(inc[0], inc[1])
      let operands = rtlgen_apply(ih[0], [
        runs[2], wf[2], more(both), target, keep(both), lift("regs_valid", inc[1], valid),
      ])
      if i == 10 { intro([operands, emitted]) } else { intro([operands, emitted, write()]) }
    }
    3 | 11 => {
      let branch = (k : Int, env : @kernel.Thm, saved : @kernel.Thm) => {
        let start = [runs[k], wf[k], env]
        let rest = if i == 11 {
          [saved]
        } else {
          let dest = @bool.ispec(rtlgen_expr_arg(runs[k]), cminorgen_apply("rtlgen_write_dest", [write()]))
          let valid = if k == 0 { hs[5] } else { lift("reg_valid", inc[0], hs[5]) }
          [dest, saved, valid]
        }
        rtlgen_apply(ih[2 - k], start + rest)
      }
      let no = branch(0, map, pr)
      let yes = branch(1, more(inc[0]), keep(inc[0]))
      let both = combine(inc[0], inc[1])
      let guarded = rtlgen_apply(ih[0], [runs[2], wf[2], more(both), keep(both)])
      intro([guarded, fragment(inc[2], yes), fragment(combine(inc[1], inc[2]), no)])
    }
    4 | 12 => {
      let fresh = cminorgen_apply("rtlgen_new_reg_not_in_map", [runs[0], map])
      let valid = cminorgen_apply("rtlgen_new_reg_valid", [runs[0]])
      let scope = cminorgen_apply("rtlgen_add_letvar_valid", [more(inc[0]), valid])
      let rest = if i == 12 {
        [keep(inc[0])]
      } else {
        let newreg = cminorgen_apply("rtlgen_new_reg_fresh", [runs[0]])
        let neq = cminorgen_apply("rtlgen_valid_fresh_different", [hs[5], newreg])
        let dest = @bool.ispec(rtlgen_expr_arg(runs[1]), cminorgen_apply("rtlgen_write_let", [write(), neq]))
        [dest, keep(inc[0]), lift("reg_valid", inc[0], hs[5])]
      }
      let body = rtlgen_apply(ih[1], [runs[1], wf[1], scope] + rest)
      let target = cminorgen_apply("rtlgen_new_reg_target_ok", [map, pr, runs[0]])
      let dest = cminorgen_apply("rtlgen_target_dest", [@bool.ispec(rtlgen_expr_arg(runs[2]), target)])
      let both = combine(inc[0], inc[1])
      let bound = rtlgen_apply(ih[0], [
        runs[2], wf[2], more(both), dest, keep(both), lift("reg_valid", inc[1], valid),
      ])
      intro([fresh, bound, fragment(inc[2], body)])
    }
    _ => {
      let (head, tail) = @bool.conj_pair(cminorgen_apply("rtlgen_target_regs_uncons", [hs[3]]))
      let (r, rl) = @bool.conj_pair(cminorgen_apply("rtlgen_regs_valid_uncons", [hs[5]]))
      let protect = cminorgen_apply("rtlgen_regs_valid_cons", [r, pr])
      let suffix = rtlgen_apply(ih[1], [runs[0], wf[0], map, tail, protect, rl])
      let dest = cminorgen_apply("rtlgen_target_dest", [head])
      let first = rtlgen_apply(ih[0], [
        runs[1], wf[1], more(inc[0]), dest, keep(inc[0]), lift("reg_valid", inc[0], r),
      ])
      intro([first, fragment(inc[1], suffix)])
    }
  }
}

///|
fn rtlgen_expr_charact_step(i : Int, ih : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let lists = i == 8 || i == 9
  let split = if lists { cases_on("rl", "List[Positive]", "list") } else { @tactics.all_tac }
  let op = if lists { "exprlist" } else if i < 8 { "expr" } else { "condexpr" }
  let unfold = rw([thm("rtlgen_transl_" + op), thm("rtlgen_error"), @ind_types.distinctness("res")])
  if i == 8 {
    return seq([
      gens, split, unfold, rw([thm("rtlgen_ret"), @ind_types.injectivity("res"), @pair.thm("PAIR_EQ")]),
      @tactics.repeat_tac(@tactics.strip_tac), subst_vars(),
      @tactics.match_accept_tac(cminorgen_constructor("rtlgen_tr_exprlist", 0, [])),
    ])
  }
  let expr = "transl_expr"
  let cond = "transl_condexpr"
  let args = "transl_exprlist"
  let ops = match i {
    0 => ["find_var", "add_move"]
    5 => ["find_letvar", "add_move"]
    3 => [expr, expr, cond]
    11 => [cond, cond, cond]
    4 => ["new_reg", expr, expr]
    12 => ["new_reg", cond, expr]
    9 => [args, expr]
    _ => ["alloc_regs", "add_instr", args]
  }
  let expand = @simp.rewrite_rule(@list.List([thm("rtlgen_preserves")]))
  seq([gens, split, unfold, cminorgen_intros(if i < 10 { 6 } else { 4 }, hs =>
    rtlgen_runs(ops.length(), hs[0], runs => {
      let wf = [hs[1]]
      let inc = []
      for j, run in runs {
        let law = expand(thm("rtlgen_" + ops[j] + "_preserves"))
        let (valid, growth) = @bool.conj_pair(rtlgen_apply(law, [wf[j], run]))
        wf.push(valid)
        inc.push(growth)
      }
      @tactics.accept_tac(rtlgen_expr_fragment(i, ih, hs, runs, wf, inc))
    }))])
}

///|
fn prove_rtlgen_expr_charact() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let cases = []
  for i = 0; i < 13; i = i + 1 {
    let k = i
    cases.push(if i == 0 || i == 5 || i == 8 {
      rtlgen_expr_charact_step(i, [])
    } else {
      seq([gens, @tactics.disch_then(h => rtlgen_expr_charact_step(k, @bool.conjuncts_rule(h).to_array()))])
    })
  }
  let specs = rtlgen_expr_specs().map(s => "(" + s + ")")
  let all = @tactics.prove(@common.tm(specs.join(" && ")), seq([
    @tactics.match_mp_tac(thm("cminorsel_expr_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(cases)),
  ]))
  let parts = @bool.conjuncts_rule(all).to_array()
  record("rtlgen_transl_exprlist_charact", parts[1], "lemma")
  record("rtlgen_transl_condexpr_charact", parts[2], "lemma")
  lemma("rtlgen_transl_expr_charact",
    rtlgen_expr_success + "∀ pr : List[Positive], " + rtlgen_expr_input + (
      #|rtlgen_target_reg_ok(m, pr, a, rd) → rtlgen_regs_valid(pr, s) → rtlgen_reg_valid(rd, s) →
      #|rtlgen_tr_expr(rtlgen_st_code(t), m, pr, a, ns, nd, rd, NONE)
    ), seq([gens, cminorgen_intros(6, hs => {
      let dest = cminorgen_apply("rtlgen_target_dest", [hs[3]])
      @tactics.accept_tac(rtlgen_apply(parts[0], [hs[0], hs[1], hs[2], dest, hs[4], hs[5]]))
    })]))
  lemma("rtlgen_transl_expr_assign_charact",
    "∀ id : Positive, " + rtlgen_expr_success + rtlgen_expr_input + (
      #|rtlgen_reg_map_ok(m, rd, SOME(id)) →
      #|rtlgen_tr_expr(rtlgen_st_code(t), m, NIL, a, ns, nd, rd, SOME(id))
    ), seq([gens, cminorgen_intros(4, hs => {
      let ok = cminorgen_apply("rtlgen_assign_dest", [hs[2], hs[3]])
      let (dest, valid) = @bool.conj_pair(@bool.ispec(rtlgen_expr_arg(hs[0]), ok))
      let empty = @bool.ispec(@kernel.dest_comb(@kernel.concl(hs[1])).1, thm("rtlgen_regs_valid_nil"))
      @tactics.accept_tac(rtlgen_apply(parts[0], [hs[0], hs[1], hs[2], dest, empty, valid]))
    })]))
}

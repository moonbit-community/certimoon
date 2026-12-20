// CompCert v3.18, backend/RTLgenproof.v, store case of
// transl_step_correct. See rtlgen.mbt for the license.

///|
// Address operands run before the value expression. Their registers
// are protected until the final Istore reads both operands.
fn rtlgen_step_store() -> @tactics.Tactic raise {
  let unchanged = @tactics.prove(@common.tm((
    $|∀ rl : List[Positive], ∀ rs : \{rtlgen_rs}, ∀ rs' : \{rtlgen_rs},
    #|(∀ r : Positive, MEM(r, rl) → pmap_get(r, rs') == pmap_get(r, rs)) →
    #|  MAP((r : Positive) => pmap_get(r, rs'), rl) == MAP((r : Positive) => pmap_get(r, rs), rl)
  )), seq([
    @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_tac, @tactics.match_mp_tac(@lists.thm("MAP_EQ")),
    rw([@equal.gsym(@lists.thm("ALL_MEM"))]), @tactics.first_assum(h => @tactics.accept_tac(h)),
  ]))
  g => {
    let fact = (key : String) => cminorgen_fact(g, key)
    let genvs = @simp.rewrite_rule(@list.List([thm("rtlgen_expr_genvs")]))(fact("rtlgen_expr_genvs"))
    let symbols = cminorgen_apply("eval_addressing_preserved", [@bool.conjunct1(genvs)])
    let cs = rtlgen_step_start(g)[0]
    rtlgen_step_eval(g, "exprlist", fact("rtlgen_match_env"), fact("mem_extends"), args =>
      rtlgen_step_eval(g, "expr", args[1], args[4], value => {
        let same = @drule.match_mp(unchanged)(value[3])
        let operands = @simp.rewrite_rule(@list.List([@equal.sym(same)]))(args[2])
        let addr = cminorgen_apply("eval_addressing_lessdef", [operands, fact("eval_addressing")])
        let run = @simp.rewrite_rule(@list.List([thm("E0_left")]))(
          cminorgen_apply("smallstep_star_append", [args[0], value[0]]))
        @tactics.choose_then(h => {
          let (ev, less) = @bool.conj_pair(h)
          let eval = @simp.rewrite_rule(@list.List([@equal.gsym(symbols)]))(ev)
          let stored = cminorgen_apply("mem_storev_extends", [value[4], fact("mem_storev"), less, value[2]])
          @tactics.choose_then(post => {
            let (write, ext) = @bool.conj_pair(post)
            let step = @bool.spec(cs, cminorgen_constructor("rtl_step", 3, [fact("ptree_get"), eval, write]))
            let right = cminorgen_apply("smallstep_plus_right", [run, step])
            let trace = @equal.sym(@bool.spec(@common.tm("(NIL : List[Event])"), thm("E0_left")))
            rtlgen_plus(@drule.match_mp(right)(trace), rtlgen_match_skip(g, value[1], ext))
          })(stored)
        })(addr)
      }))(g)
  }
}

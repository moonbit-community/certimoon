// CompCert's backend/Unusedglobproof.v (v3.18), calls and builtin
// arguments. The coercion from a global environment to Senv is explicit.

///|
fn unusedglob_apply(rule : @kernel.Thm, premises : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let mut result = rule
  for premise in premises {
    result = @drule.match_mp(result)(premise)
  }
  result
}

///|
fn prove_unusedglob_find_function() -> Unit raise {
  let prog = unusedglob_program
  let ge = unusedglob_ge
  let tge = unusedglob_tge
  let rs = unusedglob_regset
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let r = tm("(r : Positive)")
  let id = tm("(id : Positive)")
  let b = tm("(b : Positive)")
  let tb = tm("(tb : Positive)")
  let delta = tm("(delta : Int)")
  let fptr = thm("genv_find_funct_ptr_iff")
  let find = thm("rtl_find_function")
  let distinct = @ind_types.distinctness("option")
  let rw_rule = (facts : Array[@kernel.Thm], theorem : @kernel.Thm) =>
    @simp.rewrite_rule(@list.List(facts))(theorem)
  lemma(
    "unusedglob_find_function_inject",
    unusedglob_programs + "∀ used : \{unusedglob_set}, ∀ j : \{unusedglob_inj}, ∀ ros : Sum[Positive, Positive], ∀ rs : \{rs}, ∀ fd : Fundef[Rtl_function], ∀ trs : \{rs}, unusedglob_meminj_preserves_globals(p, tp, used, j) → rtl_find_function(\{ge}, ros, rs) == SOME(fd) → (match ros { INL(r) => unusedglob_regset_inject(j, rs, trs); INR(id) => unusedglob_kept(used, id) }) → rtl_find_function(\{tge}, ros, trs) == SOME(fd) && (∀ id : Positive, unusedglob_ref_fundef(fd, id) → unusedglob_kept(used, id))",
    seq([
      gens, @tactics.disch_then(globals => {
        let fields = @bool.conjuncts_rule(rw_rule([thm("unusedglob_meminj_preserves_globals")], globals)).to_array()
        let symbols = rw_rule([thm("unusedglob_symbols_inject_2")], fields[1])
        let defs = rw_rule([thm("unusedglob_defs_inject")], fields[3])
        let finish = (mapping : @kernel.Thm, function : @kernel.Thm, facts : Array[@kernel.Thm]) => {
          let preserved = unusedglob_apply(defs, [mapping, rw_rule([fptr], function)])
          let (definition, rest) = @bool.conj_pair(preserved)
          let (zero, kept) = @bool.conj_pair(rest)
          rw(facts + [
            zero, @equal.gsym(thm("integers_zero")), thm("integers_add_zero"),
            thm("genv_find_funct_find_funct_ptr"), fptr, definition,
            thm("unusedglob_ref_def"), rw_rule([thm("unusedglob_ref_def")], kept),
          ])
        }
        @tactics.disj_cases_then2(
          @tactics.x_choose_then(r)(which => seq([
            rw([which, find]),
            @tactics.disch_then(found => @tactics.disch_then(regs => {
              let source_ptr = @drule.match_mp(thm("genv_find_funct_inv"))(found)
              @tactics.x_choose_then(b)(ptr => {
                let source_function = rw_rule([ptr, thm("genv_find_funct_find_funct_ptr")], found)
                let pointwise = rw_rule([thm("unusedglob_regset_inject")], regs)
                let point = rw_rule([ptr, thm("val_inject_ptr_l")], @bool.spec(r, pointwise))
                @tactics.x_choose_then(tb)(part => @tactics.x_choose_then(delta)(pair => {
                  let (mapped, target_ptr) = @bool.conj_pair(pair)
                  finish(mapped, source_function, [target_ptr])
                })(part))(point)
              })(source_ptr)
            })),
          ])),
          @tactics.x_choose_then(id)(which => seq([
            rw([which, find]),
            @tactics.disj_cases_then2(
              absent => rw([absent, distinct, @equal.gsym(distinct)]),
              @tactics.x_choose_then(b)(sym => seq([
                rw([sym]), @tactics.disch_then(found => @tactics.disch_then(kept => {
                  let translated = @bool.mp(@bool.mp(
                    @bool.specl(@list.List([id, b]), symbols), kept,
                  ), sym)
                  @tactics.x_choose_then(tb)(pair => {
                    let (target, mapped) = @bool.conj_pair(pair)
                    finish(mapped, found, [target])
                  })(translated)
                })),
              ])),
            )(@bool.ispec(tm("genv_find_symbol(genv_globalenv((p : \{prog})), (id : Positive))"), @ind_types.cases("option"))),
          ])),
        )(@bool.ispec(tm("(ros : Sum[Positive, Positive])"), @ind_types.cases("sum")))
      }),
    ]),
  )
}

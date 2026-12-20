// CompCert v3.18, RTLgenspec.v and RTLgenproof.v. See rtlgen.mbt.
// Separating evaluation of the embedded expressions from the remaining
// builtin syntax lets RTL read their more-defined values from registers.

///|
fn prove_rtlgen_builtin_result() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = "∀ m : Rtlgen_mapping, ∀ ty : Xtype, ∀ res : Builtin_res[Positive], "
  let res = thm("rtlgen_convert_builtin_res")
  let ret = [thm("rtlgen_ret"), @ind_types.injectivity("res"), @pair.thm("PAIR_EQ")]
  let cases = seq([
    cases_on("res", "Builtin_res[Positive]", "builtin_res"), rw([res]), @tactics.try_tac(@class.cond_cases_tac),
    rw([thm("rtlgen_error"), @ind_types.distinctness("res")] + ret),
    @tactics.disch_then(h => {
      let run = @drule.match_mp(thm("rtlgen_bind_inversion"))(h) catch {
        _ => return @tactics.strip_assume_tac(h)
      }
      @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List(ret))(run))
    }), subst_vars(),
  ])
  let (mapped, rest) = @bool.conj_pair(thm("rtlgen_tr_builtin_res_rules"))
  let (ignored, unused) = @bool.conj_pair(rest)
  lemma("rtlgen_convert_builtin_res_charact", ctx + (
    #|∀ s : Rtlgen_state, ∀ res' : Builtin_res[Positive], ∀ t : Rtlgen_state,
    #|rtlgen_convert_builtin_res(m, ty, res, s) == OK((res', t)) → rtlgen_map_valid(m, s) →
    #|  rtlgen_tr_builtin_res(m, res, res')
  ), seq([gens, cases, @tactics.disch_tac, @tactics.first(@list.List([
    @tactics.match_accept_tac(ignored), seq([@tactics.match_mp_tac(mapped), op_meson([thm("rtlgen_find_var_inv")])]),
    seq([@tactics.match_mp_tac(unused), op_meson([thm("rtlgen_new_reg_not_in_map")])]),
  ]))]))
  lemma("rtlgen_convert_builtin_res_preserves", ctx +
    "rtlgen_preserves(rtlgen_convert_builtin_res(m, ty, res))",
    seq([rw([thm("rtlgen_preserves")]), gens, @tactics.disch_tac, cases,
      op_meson([thm("rtlgen_find_var_inv"), thm("rtlgen_new_reg_wf"),
        thm("rtlgen_new_reg_incr"), thm("rtlgen_state_incr_refl")])]))
}

///|
let rtlgen_ba_value : String = "genv_to_senv(ge), (v : Val) => v, sp, m, "

///|
fn prove_rtlgen_builtin_inversion() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let list = thm("rtlgen_exprlist_of_expr_list")
  let app = @lists.thm("APPEND")
  let conv = thm("rtlgen_convert_builtin_arg")
  let pair = [@pair.thm("FST"), @pair.thm("SND")]
  let eval = "cminorsel_eval_exprlist(ge, sp, e, m, NIL, "
  let list_eq = @tactics.prove(tm((
    #|∀ al : List[Cminorsel_expr], ∀ bl : List[Cminorsel_expr],
    #|rtlgen_exprlist_of_expr_list(APPEND(al, bl)) ==
    #|  cminorsel_app_exprlist(rtlgen_exprlist_of_expr_list(al), rtlgen_exprlist_of_expr_list(bl))
  )), seq([@lists.list_induct_tac, @simp.asm_rewrite_tac(@list.List([list, app, thm("cminorsel_app_exprlist")]))]))
  lemma("rtlgen_eval_exprlist_append", cminorsel_eval_context + (
    #|∀ al1 : List[Cminorsel_expr], ∀ vl1 : List[Val], ∀ al2 : List[Cminorsel_expr], ∀ vl2 : List[Val],
    #|cminorsel_eval_exprlist(ge, sp, e, m, le, rtlgen_exprlist_of_expr_list(al1), vl1) →
    #|cminorsel_eval_exprlist(ge, sp, e, m, le, rtlgen_exprlist_of_expr_list(al2), vl2) →
    #|cminorsel_eval_exprlist(ge, sp, e, m, le, rtlgen_exprlist_of_expr_list(APPEND(al1, al2)), APPEND(vl1, vl2))
  ), seq([rw([list_eq]), op_meson([thm("cminorsel_eval_app_exprlist")])]))
  let append = thm("rtlgen_eval_exprlist_append")
  let rules = @bool.conjuncts_rule(thm("eval_builtin_arg_rules")).to_array()
  let lists = @bool.conjuncts_rule(thm("cminorsel_eval_exprlist_rules")).to_array()
  let val_rule = @simp.rewrite_rule(@list.List([]))(@bool.ispecl(@list.List([
    tm("genv_to_senv((ge : Cminorsel_genv))"), tm("(sp : Val)"), tm("(m : Mem)"), tm("(v : Val) => v"),
  ]), rules[0]))
  let address = [thm("senv_symbol_address"), thm("genv_to_senv_fields"), @equal.gsym(thm("genv_symbol_address"))]
  let param = thm("params_of_builtin_arg")
  let values = (a : String) => @tactics.exists_tac(tm("(\{a} : List[Val])"))
  let joined = values("APPEND((left : List[Val]), (right : List[Val]))")
  let left = @tactics.x_choose_then(tm("(left : List[Val])"))
  let right = @tactics.x_choose_then(tm("(right : List[Val])"))
  let args = "∀ a : Builtin_arg[Cminorsel_expr], ∀ v : Val, "
  lemma("rtlgen_invert_eval_builtin_arg", selectop_ctx + args + (
    #|cminorsel_eval_builtin_arg(ge, sp, e, m, a, v) →
    #|  (∃ vl : List[Val],
    $|   \{eval}rtlgen_exprlist_of_expr_list(params_of_builtin_arg(a)), vl) &&
    $|   eval_builtin_arg(\{rtlgen_ba_value}FST(rtlgen_convert_builtin_arg(a, vl)), v) &&
    #|   (∀ more : List[Val], rtlgen_convert_builtin_arg(a, APPEND(vl, more)) ==
    #|     (FST(rtlgen_convert_builtin_arg(a, vl)), more)))
  ), seq([
    @tactics.match_mp_tac(thm("cminorsel_eval_builtin_arg_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(rules.mapi((i, intro) => {
      if i == 10 {
        return seq([gens, @tactics.disch_then(h => left(l => right(r => {
          let p = @bool.conjunct2(@bool.conjunct2(l))
          let q = @bool.conjunct2(@bool.conjunct2(r))
          seq([joined, rw([param, conv, @equal.gsym(@lists.thm("APPEND_ASSOC")), p, q] + pair),
            @tactics.repeat_tac(@tactics.conj_tac), op_meson([l, r, append, intro])])
        })(@bool.conjunct2(h)))(@bool.conjunct1(h)))])
      }
      let witness = match i {
        0 => "[v]"
        9 => "[v1, v2]"
        _ => "NIL"
      }
      let target = match i {
        0 => @tactics.match_accept_tac(val_rule)
        5 | 7 => seq([@tactics.match_mp_tac(intro), rw(address), @simp.asm_rewrite_tac(@list.List([]))])
        8 => {
          let at = @bool.ispecl(@list.List([
            tm("(v : Val) => v"), tm("(sp : Val)"), tm("(m : Mem)"), tm("genv_to_senv((ge : Cminorsel_genv))"),
          ]), intro)
          @tactics.match_accept_tac(@simp.rewrite_rule(@list.List(address))(at))
        }
        9 => seq([@tactics.match_mp_tac(intro), @tactics.conj_tac, @tactics.match_accept_tac(val_rule)])
        _ => @tactics.match_accept_tac(intro)
      }
      seq([gens, @tactics.repeat_tac(@tactics.strip_tac), values(witness),
        rw([param, conv, list, app] + pair),
        @tactics.thenl(@tactics.conj_tac, @list.List([op_meson(lists), target]))])
    }))),
  ]))
  let (nil, cons) = @bool.conj_pair(thm("list_forall2_rules"))
  lemma("rtlgen_invert_eval_builtin_args", selectop_ctx + (
    #|∀ al : List[Builtin_arg[Cminorsel_expr]], ∀ vl : List[Val],
    #|list_forall2(cminorsel_eval_builtin_arg(ge, sp, e, m), al, vl) →
    #|  (∃ vs : List[Val],
    $|   \{eval}rtlgen_exprlist_of_expr_list(params_of_builtin_args(al)), vs) &&
    $|   eval_builtin_args(\{rtlgen_ba_value}rtlgen_convert_builtin_args(al, vs), vl))
  ), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
    rw([thm("eval_builtin_args")]), @tactics.match_mp_tac(thm("list_forall2_induct_at")),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([values("NIL"), rw([thm("params_of_builtin_args"), list, thm("rtlgen_convert_builtin_args"),
        nil, lists[0]])]),
      seq([gens, @tactics.disch_then(h => {
        let first = cminorgen_apply("rtlgen_invert_eval_builtin_arg", [@bool.conjunct1(h)])
        let tail = @bool.conjunct2(@bool.conjunct2(h))
        left(l => right(r => seq([
          joined, rw([thm("params_of_builtin_args"), thm("rtlgen_convert_builtin_args"),
            @bool.conjunct2(@bool.conjunct2(l))] + pair),
          @tactics.conj_tac, op_meson([append, cons, l, r]),
        ]))(tail))(first)
      })]),
    ])),
  ]))
}

///|
fn prove_rtlgen_builtin() -> Unit raise {
  prove_rtlgen_builtin_result()
  prove_rtlgen_builtin_inversion()
  prove_rtlgen_builtin_translation()
}

///|
fn prove_rtlgen_builtin_translation() -> Unit raise {
  let tm = @common.tm
  let ctx = "∀ ge : Cminorsel_genv, ∀ sp : Val, ∀ m : Mem, ∀ rs : \{rtlgen_rs}, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let fixed = seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac])
  let target = "genv_to_senv(ge), (r : Positive) => pmap_get(r, rs), sp, m, "
  let less = "val_lessdef_list(vl, MAP((r : Positive) => pmap_get(r, rs), rl)) → "
  let pair = [@pair.thm("FST"), @pair.thm("SND")]
  let arg = thm("rtlgen_convert_builtin_arg")
  let rules = @bool.conjuncts_rule(thm("eval_builtin_arg_rules")).to_array()
  let reg = @simp.rewrite_rule(@list.List([]))(@bool.ispecl(@list.List([
    tm("genv_to_senv((ge : Cminorsel_genv))"), tm("(sp : Val)"), tm("(m : Mem)"),
    tm("(r : Positive) => pmap_get(r, (rs : \{rtlgen_rs}))"),
  ]), rules[0]))
  let refl = @bool.conjunct1(thm("val_lessdef_rules"))
  let inv = @tactics.disch_then(h => seq([
    @tactics.mp_tac(@simp.once_rewrite_rule(@list.List([thm("eval_builtin_arg_cases")]))(h)),
    rw([@ind_types.distinctness("builtin_arg"), @ind_types.injectivity("builtin_arg")]),
    @tactics.conv_tac(@equal.depth_conv(@equal.changed_conv(@ind_types.unwind_conv))),
    rw([]), @tactics.strip_tac, subst_vars(),
  ]))
  let read = seq([
    gens, cases_on("vl", "List[Val]", "list"), cases_on("rl", "List[Positive]", "list"),
    rw([arg, @lists.thm("MAP"), thm("val_lessdef_list_nil"), thm("val_lessdef_list_cons"),
      @ind_types.distinctness("list")] + pair),
    strip, @tactics.pop_assum(h => @tactics.mp_tac(h)), inv, op_meson([reg, rules[1], refl]),
  ])
  // Both compound arguments and lists thread the tail of the input.
  // Use the first induction result to supply the second lessdef premise.
  let chain = (first : @kernel.Thm, second : @kernel.Thm, finish : Array[@kernel.Thm]) =>
    @tactics.pop_assum(eb => @tactics.pop_assum(ea => @tactics.pop_assum(ld => {
      let left = @drule.match_mp(@drule.match_mp(first)(ld))(ea)
      @tactics.choose_then(l => {
        let next = @bool.conjunct2(@bool.conjunct2(l))
        let right = @drule.match_mp(@drule.match_mp(second)(next))(eb)
        @tactics.choose_then(r => op_meson([l, r] + finish))(right)
      })(left)
    })))
  let compound = (i : Int) => seq([
    gens, @tactics.disch_then(ih => {
      let ptr = thm("archi_ptr64")
      let eval = @simp.rewrite_rule(@list.List([ptr]))(rules[i])
      let combine = thm(if i == 9 { "longofwords_lessdef" } else { "addl_lessdef" })
      seq([gens, rw([arg] + pair), @tactics.disch_tac, inv, rw([ptr]),
        chain(@bool.conjunct1(ih), @bool.conjunct2(ih), [eval, combine])])
    }),
  ])
  lemma("rtlgen_transl_eval_builtin_arg", ctx + (
    #|∀ a : Builtin_arg[Cminorsel_expr], ∀ vl : List[Val], ∀ rl : List[Positive], ∀ v : Val,
    $|\{less}eval_builtin_arg(\{rtlgen_ba_value}FST(rtlgen_convert_builtin_arg(a, vl)), v) →
    $|  (∃ v' : Val, eval_builtin_arg(\{target}FST(rtlgen_convert_builtin_arg(a, rl)), v') &&
    #|   val_lessdef(v, v') &&
    #|   val_lessdef_list(SND(rtlgen_convert_builtin_arg(a, vl)),
    #|     MAP((r : Positive) => pmap_get(r, rs), SND(rtlgen_convert_builtin_arg(a, rl)))))
  ), seq([fixed, @tactics.match_mp_tac(thm("builtin_arg_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(rules.mapi((i, intro) =>
      match i {
        0 => read
        9 | 10 => compound(i)
        _ => seq([gens, rw([arg] + pair), @tactics.disch_tac, inv, op_meson([intro, refl])])
      }))),
  ]))
  let args = thm("rtlgen_convert_builtin_args")
  let (nil, cons) = @bool.conj_pair(thm("list_forall2_rules"))
  let (lnil, lcons) = @bool.conj_pair(thm("val_lessdef_list_rules"))
  lemma("rtlgen_transl_eval_builtin_args", ctx + (
    #|∀ al : List[Builtin_arg[Cminorsel_expr]], ∀ vl : List[Val], ∀ rl : List[Positive], ∀ vs : List[Val],
    $|\{less}eval_builtin_args(\{rtlgen_ba_value}rtlgen_convert_builtin_args(al, vl), vs) →
    $|  (∃ vs' : List[Val], eval_builtin_args(\{target}rtlgen_convert_builtin_args(al, rl), vs') &&
    #|   val_lessdef_list(vs, vs'))
  ), seq([fixed, rw([thm("eval_builtin_args")]),
    @tactics.thenl(@lists.list_induct_tac, @list.List([
      seq([gens, rw([args, thm("list_forall2_nil_l")]), strip, subst_vars(), op_meson([nil, lnil])]),
      @tactics.pop_assum(ih => seq([
        gens, rw([args]), @tactics.disch_tac, @tactics.disch_then(h => @tactics.strip_assume_tac(
          @simp.once_rewrite_rule(@list.List([thm("list_forall2_cons_l")]))(h))),
        subst_vars(), chain(thm("rtlgen_transl_eval_builtin_arg"), ih, [cons, lcons]),
      ])),
    ])),
  ]))
}

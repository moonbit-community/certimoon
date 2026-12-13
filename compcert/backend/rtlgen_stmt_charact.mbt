// CompCert v3.18, backend/RTLgenspec.v. See rtlgen.mbt for the license.
// Characterize the graph produced by each successful statement translation.
// In a chain of binds, position j is the state just before run j.

///|
priv struct RtlgenPath {
  runs : Array[@kernel.Thm]
  wf : Array[@kernel.Thm]
  maps : Array[@kernel.Thm]
  growth : Array[@kernel.Thm]
}

///|
fn rtlgen_stmt_path(
  ops : Array[String],
  runs : Array[@kernel.Thm],
  hs : Array[@kernel.Thm],
) -> RtlgenPath raise {
  let wf = [hs[1]]
  let maps = [hs[2]]
  let growth = []
  let expand = @simp.rewrite_rule(@list.List([thm("rtlgen_preserves")]))
  for j, run in runs {
    let law = expand(thm("rtlgen_" + ops[j] + "_preserves"))
    let (valid, inc) = @bool.conj_pair(rtlgen_apply(law, [wf[j], run]))
    wf.push(valid)
    maps.push(cminorgen_apply("rtlgen_map_valid_incr", [inc, maps[j]]))
    growth.push(inc)
  }
  { runs, wf, maps, growth }
}

///|
fn RtlgenPath::lift(
  self : RtlgenPath, name : String, start : Int, end : Int, fact : @kernel.Thm,
) -> @kernel.Thm raise {
  let mut proof = fact
  for j = start; j < end; j = j + 1 {
    proof = cminorgen_apply("rtlgen_" + name + "_incr", [self.growth[j], proof])
  }
  proof
}

///|
fn RtlgenPath::empty(self : RtlgenPath, j : Int) -> @kernel.Thm raise {
  @bool.ispec(@kernel.dest_comb(@kernel.concl(self.wf[j])).1, thm("rtlgen_regs_valid_nil"))
}

///|
// The validity of the protected registers is needed at allocation
// time and again when the corresponding expression is compiled.
fn RtlgenPath::operand(
  self : RtlgenPath, many : Bool, alloc : Int, run : Int, protect : @kernel.Thm,
) -> @kernel.Thm raise {
  let (kind, op, tr) = if many {
    ("regs", "exprlist", "tr_exprlist")
  } else {
    ("reg", "expr", "tr_expr")
  }
  let prefix = "rtlgen_alloc_" + kind
  let target = cminorgen_apply(prefix + "_target_ok", [self.maps[alloc], protect, self.runs[alloc]])
  let valid = cminorgen_apply(prefix + "_valid", [self.maps[alloc], self.runs[alloc]])
  let frag = cminorgen_apply("rtlgen_transl_" + op + "_charact", [
    self.runs[run], self.wf[run], self.maps[run], target,
    self.lift("regs_valid", alloc, run, protect), self.lift(kind + "_valid", alloc + 1, run, valid),
  ])
  self.lift(tr, run + 1, self.runs.length(), frag)
}

///|
fn RtlgenPath::emitted(self : RtlgenPath, j : Int) -> @kernel.Thm raise {
  let at = cminorgen_apply("rtlgen_add_instr_at", [self.runs[j]])
  self.lift("instr_at", j + 1, self.runs.length(), at)
}

///|
// Calls through a register evaluate the callee before the arguments.
// Keep that register live while translating the argument list.
fn rtlgen_stmt_call(i : Int, path : RtlgenPath) -> @kernel.Thm raise {
  let indirect = i == 3 || i == 5
  let call = i == 3 || i == 4
  let offset = if indirect { 1 } else { 0 }
  let emit = if call { offset + 2 } else { offset + 1 }
  let facts = []
  let protect = if indirect {
    facts.push(path.operand(false, 0, emit + 2, path.empty(0)))
    let reg = cminorgen_apply("rtlgen_alloc_reg_valid", [path.maps[0], path.runs[0]])
    cminorgen_apply("rtlgen_regs_valid_cons", [reg, path.empty(1)])
  } else {
    path.empty(0)
  }
  facts.push(path.operand(true, offset, emit + 1, protect))
  facts.push(path.emitted(emit))
  if call {
    let dest = offset + 1
    facts.push(cminorgen_apply("rtlgen_alloc_optreg_map_ok", [path.maps[dest], path.runs[dest]]))
  }
  cminorgen_constructor("rtlgen_tr_stmt", i, facts)
}

///|
fn rtlgen_stmt_ops(i : Int) -> Array[String] {
  let expr = "transl_expr"
  let args = "transl_exprlist"
  let stmt = "transl_stmt"
  let emit = "add_instr"
  match i {
    1 => ["find_var", expr]
    2 => ["alloc_regs", "alloc_reg", emit, expr, args]
    3 => ["alloc_reg", "alloc_regs", "alloc_optreg", emit, args, expr]
    4 => ["alloc_regs", "alloc_optreg", emit, args]
    5 => ["alloc_reg", "alloc_regs", emit, args, expr]
    6 => ["alloc_regs", emit, args]
    7 => ["alloc_regs", "convert_builtin_res", emit, args]
    8 => [stmt, stmt]
    9 => [stmt, stmt, "transl_condexpr"]
    10 => ["reserve_instr", stmt, "update_instr", emit]
    11 => [stmt]
    16 => [stmt, "transl_label"]
    _ => []
  }
}

///|
fn rtlgen_stmt_step(
  i : Int,
  ih : Array[@kernel.Thm],
  reverse : Bool,
) -> @tactics.Tactic {
  let intro = (facts : Array[@kernel.Thm]) =>
    @tactics.match_accept_tac(cminorgen_constructor("rtlgen_tr_stmt", i, facts))
  cminorgen_intros(4, hs => {
    match i {
      12 => intro([@bool.conjunct1(cminorgen_apply("rtlgen_transl_exit_charact", [hs[0]]))])
      13 => intro([cminorgen_apply("rtlgen_transl_exitexpr_charact", [hs[0], hs[1], hs[2]])])
      15 => {
        let target = cminorgen_apply("rtlgen_return_target", [hs[3]])
        let (ok, valid) = @bool.conj_pair(@bool.ispec(rtlgen_expr_arg(hs[0]), target))
        let empty = @bool.ispec(@kernel.dest_comb(@kernel.concl(hs[1])).1, thm("rtlgen_regs_valid_nil"))
        intro([cminorgen_apply("rtlgen_transl_expr_charact", [hs[0], hs[1], hs[2], ok, empty, valid])])
      }
      17 => intro([@bool.conjunct1(cminorgen_apply("rtlgen_transl_goto_inv", [hs[0]]))])
      _ => {
        let ops = rtlgen_stmt_ops(i)
        rtlgen_runs(ops.length(), hs[0], runs => {
          let path = rtlgen_stmt_path(ops, runs, hs)
          let body = (k : Int, j : Int) => {
            let mut ret = hs[3]
            for n = 0; n < j; n = n + 1 {
              ret = cminorgen_apply("rtlgen_return_reg_ok_incr", [ret, path.growth[n]])
            }
            let graph = rtlgen_apply(ih[k], [runs[j], path.wf[j], path.maps[j], ret])
            path.lift("tr_stmt", j + 1, runs.length(), graph)
          }
          match i {
            1 => {
              let found = @bool.conjunct2(cminorgen_apply("rtlgen_find_var_inv", [runs[0]]))
              let dest = cminorgen_constructor("rtlgen_reg_map_ok", 1, [found])
              let assign = cminorgen_apply("rtlgen_transl_expr_assign_charact", [
                runs[1], path.wf[1], path.maps[1], dest,
              ])
              intro([found, assign])
            }
            2 => {
              let protect = cminorgen_apply("rtlgen_alloc_regs_valid", [path.maps[0], runs[0]])
              intro([path.operand(true, 0, 4, path.empty(0)), path.operand(false, 1, 3, protect), path.emitted(2)])
            }
            3 | 4 | 5 | 6 => @tactics.match_accept_tac(rtlgen_stmt_call(i, path))
            7 => {
              let dest = cminorgen_apply("rtlgen_convert_builtin_res_charact", [runs[1], path.maps[1]])
              intro([path.operand(true, 0, 3, path.empty(0)), path.emitted(2), dest])
            }
            8 => intro([body(1, 0), body(0, 1)])
            9 => {
              let testcond = cminorgen_apply("rtlgen_transl_condexpr_charact", [
                runs[2], path.wf[2], path.maps[2], path.empty(2),
              ])
              let yes = if reverse { 1 } else { 0 }
              intro([body(0, yes), body(1, 1 - yes), testcond])
            }
            10 => {
              let back = cminorgen_apply("rtlgen_update_instr_at", [runs[2]])
              intro([body(0, 1), path.emitted(3), path.lift("instr_at", 3, 4, back)])
            }
            11 => intro([body(0, 0)])
            _ => {
              let label = cminorgen_apply("rtlgen_transl_label_inv", [runs[1]])
              @tactics.choose_then(n => @tactics.choose_then(u => {
                let facts = @bool.conjuncts_rule(u).to_array()
                let at = cminorgen_apply("rtlgen_update_instr_at", [facts[1]])
                seq([@tactics.subst1_tac(facts[2]), intro([facts[0], at, body(0, 0)])])
              })(n))(label)
            }
          }
        })
      }
    }
  })
}

///|
fn prove_rtlgen_stmt_charact() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let target = @bool.conjuncts_rule(thm("rtlgen_target_reg_ok_rules")).to_array()[2]
  lemma("rtlgen_return_target", (
    #|∀ s : Rtlgen_state, ∀ m : Rtlgen_mapping, ∀ r : Positive,
    #|rtlgen_return_reg_ok(s, m, SOME(r)) →
    #|  (∀ a : Cminorsel_expr, rtlgen_target_reg_ok(m, NIL, a, r) && rtlgen_reg_valid(r, s))
  ), seq([
    rw([thm("rtlgen_return_reg_ok_cases"), @ind_types.distinctness("option"), @ind_types.injectivity("option")]),
    op_meson([@lists.thm("MEM"), target]),
  ]))
  let step = (i : Int) => rtlgen_stmt_step(i, [], false)
  let tr = thm("rtlgen_transl_stmt")
  let plain = (i : Int) => seq([gens, rw([tr]), step(i)])
  let trivial = (i : Int) => seq([
    rw([tr, thm("rtlgen_ret"), @ind_types.injectivity("res"), @pair.thm("PAIR_EQ")]),
    @tactics.repeat_tac(@tactics.strip_tac), subst_vars(),
    @tactics.match_accept_tac(cminorgen_constructor("rtlgen_tr_stmt", i, [])),
  ])
  let call = (i : Int, name : String) => seq([
    gens, @tactics.thenl(cases_on(name, "Sum[Cminorsel_expr, Positive]", "sum"),
      @list.List([plain(i), plain(i + 1)])),
  ])
  let recursive = (i : Int) => seq([
    gens, @tactics.disch_then(h => {
      let ih = @bool.conjuncts_rule(h).to_array()
      let finish = if i == 9 {
        @tactics.thenl(@class.cond_cases_tac, @list.List([
          rtlgen_stmt_step(i, ih, true), rtlgen_stmt_step(i, ih, false),
        ]))
      } else {
        rtlgen_stmt_step(i, ih, false)
      }
      seq([gens, rw([tr]), finish])
    }),
  ])
  let ret = seq([
    gens, @tactics.thenl(cases_on("a", "Option[Cminorsel_expr]", "option"), @list.List([
      trivial(14), seq([
        cases_on("rret", "Option[Positive]", "option"),
        rw([tr, thm("rtlgen_error"), @ind_types.distinctness("res")]), step(15),
      ]),
    ])),
  ])
  lemma("rtlgen_transl_stmt_charact", (
    $|∀ likely : \{rtlgen_likely}, ∀ m : Rtlgen_mapping, ∀ stmt : Cminorsel_stmt, ∀ nd : Positive,
    #|∀ nexits : List[Positive], ∀ ngoto : Ptree_tree[Positive], ∀ nret : Positive, ∀ rret : Option[Positive],
    #|∀ s : Rtlgen_state, ∀ ns : Positive, ∀ t : Rtlgen_state,
    #|rtlgen_transl_stmt(likely, m, stmt, nd, nexits, ngoto, nret, rret, s) == OK((ns, t)) →
    #|rtlgen_st_wf(s) → rtlgen_map_valid(m, s) → rtlgen_return_reg_ok(s, m, rret) →
    #|rtlgen_tr_stmt(rtlgen_st_code(t), m, stmt, ns, nd, nexits, ngoto, nret, rret)
  ), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.match_mp_tac(thm("cminorsel_stmt_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
      seq([gens, trivial(0)]), plain(1), plain(2), call(3, "a2"), call(5, "a1"), plain(7),
      recursive(8), recursive(9), recursive(10), recursive(11), plain(12), plain(13),
      ret, recursive(16), plain(17),
    ])),
  ]))
}

// CompCert's backend/Tunnelingproof.v (v3.18), preservation of semantics.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. Location sets and memories are related by lessdef and extends.

///|
fn define_tunneling_states() -> Unit raise {
  def("tunneling_tunneled_block",
    "∀ f : Ltl_function, ∀ b : Ltl_bblock, tunneling_tunneled_block(f, b) == tunneling_tunnel_block(tunneling_record_gotos(f), b)")
  def("tunneling_tunneled_code",
    "∀ f : Ltl_function, tunneling_tunneled_code(f) == ptree_map1(tunneling_tunneled_block(f), ltl_fn_code(f))")
  def("tunneling_locmap_lessdef",
    "∀ ls : Locmap_t, ∀ tls : Locmap_t, tunneling_locmap_lessdef(ls, tls) == (∀ l : Loc, val_lessdef(ls(l), tls(l)))")
  relation("tunneling_match_stackframes", "(Ltl_stackframe, Ltl_stackframe) -> Bool", [
    (
      $|tunneling_locmap_lessdef(ls, tls) →
      $| tunneling_match_stackframes(Ltl_Stackframe(f, sp, ls, bb),
      $|   Ltl_Stackframe(tunneling_tunnel_function(f), sp, tls, tunneling_tunneled_block(f, bb)))
    ),
  ])
  let facts = "list_forall2(tunneling_match_stackframes, s, ts) && tunneling_locmap_lessdef(ls, tls) && mem_extends(m, tm)"
  let tf = "tunneling_tunnel_function(f)"
  let tgt = "tunneling_branch_target(f)"
  let target = "Ltl_State(ts, \{tf}, sp, \{tgt}(pc), tls, tm)"
  relation("tunneling_match_states", "(Ltl_state, Ltl_state) -> Bool", [
    "\{facts} → tunneling_match_states(Ltl_State(s, f, sp, pc, ls, m), \{target})",
    "\{facts} → tunneling_match_states(Ltl_Block(s, f, sp, bb, ls, m), Ltl_Block(ts, \{tf}, sp, tunneling_tunneled_block(f, bb), tls, tm))",
    "\{facts} → tunneling_match_states(Ltl_Block(s, f, sp, CONS(Lbranch(pc), bb), ls, m), \{target})",
    (
      $|\{facts} && \{tgt}(pc) == \{tgt}(pc2) →
      $| tunneling_match_states(Ltl_Block(s, f, sp, CONS(Lcond(cond, args, pc, pc2), bb), ls, m), \{target})
    ),
    "\{facts} → tunneling_match_states(Ltl_Callstate(s, fd, ls, m), Ltl_Callstate(ts, tunneling_tunnel_fundef(fd), tls, tm))",
    "\{facts} → tunneling_match_states(Ltl_Returnstate(s, ls, m), Ltl_Returnstate(ts, tls, tm))",
  ])
  def("tunneling_measure",
    (
      $|tunneling_measure(Ltl_State(s, f, sp, pc, ls, m)) == tunneling_count_gotos(f, pc) * 2 &&
      $|tunneling_measure(Ltl_Block(s, f, sp, bb, ls, m)) ==
      $| (match bb {
      $|   CONS(Lbranch(pc), rest) => tunneling_count_gotos(f, pc) * 2 + 1;
      $|   CONS(Lcond(cond, args, pc1, pc2), rest) =>
      $|     (if tunneling_count_gotos(f, pc1) <= tunneling_count_gotos(f, pc2) {
      $|       tunneling_count_gotos(f, pc2) } else { tunneling_count_gotos(f, pc1) }) * 2 + 1;
      $|   other => 0
      $| }) &&
      $|tunneling_measure(Ltl_Callstate(s, fd, ls, m)) == 0 &&
      $|tunneling_measure(Ltl_Returnstate(s, ls, m)) == 0
    ))
}

///|
fn prove_tunneling_locmap() -> Unit raise {
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = kildall_asm_rw
  let meson = op_meson
  let ld = thm("tunneling_locmap_lessdef")
  let lessdef = thm("val_lessdef_rules")
  let val_list = thm("val_lessdef_list_rules")
  lemma("tunneling_reglist_lessdef",
    "∀ rl : List[Mreg], ∀ ls1 : Locmap_t, ∀ ls2 : Locmap_t, tunneling_locmap_lessdef(ls1, ls2) → val_lessdef_list(ltl_reglist(ls1, rl), ltl_reglist(ls2, rl))",
    seq([
      @lists.list_induct_tac,
      rw([thm("ltl_reglist"), @lists.thm("MAP"), ld]),
      @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([thm("ltl_reglist"), ld]))),
      meson([val_list]),
    ]))
  let set = thm("locmap_set")
  lemma("tunneling_locmap_set_lessdef",
    (
      $|∀ ls1 : Locmap_t, ∀ ls2 : Locmap_t, ∀ v1 : Val, ∀ v2 : Val, ∀ l : Loc,
      $| tunneling_locmap_lessdef(ls1, ls2) → val_lessdef(v1, v2) →
      $| tunneling_locmap_lessdef(locmap_set(l, v1, ls1), locmap_set(l, v2, ls2))
    ),
    seq([
      rw([ld, set]), strip, @tactics.repeat_tac(@class.cond_cases_tac),
      cases_on("l", "Loc", "loc"), asm_rw([]), meson([lessdef, thm("load_result_lessdef")]),
    ]))
  lemma("tunneling_locmap_set_undef_lessdef",
    (
      $|∀ ls1 : Locmap_t, ∀ ls2 : Locmap_t, ∀ l : Loc,
      $| tunneling_locmap_lessdef(ls1, ls2) → tunneling_locmap_lessdef(locmap_set(l, Vundef, ls1), ls2)
    ),
    seq([
      rw([ld, set]), strip, @tactics.repeat_tac(@class.cond_cases_tac),
      cases_on("l", "Loc", "loc"),
      @tactics.try_tac(cases_on("a2", "Typ", "typ")),
      asm_rw([thm("chunk_of_type"), thm("val_load_result")]), meson([lessdef]),
    ]))
  let set_ld = thm("tunneling_locmap_set_lessdef")
  let set_undef = thm("tunneling_locmap_set_undef_lessdef")
  for (name, result, rules) in [
    ("undef_regs_lessdef", "ltl_undef_regs(rl, ls2)", [set_ld, lessdef]),
    ("undef_regs_lessdef_1", "ls2", [set_undef]),
  ] {
    lemma("tunneling_locmap_" + name,
      "∀ rl : List[Mreg], ∀ ls1 : Locmap_t, ∀ ls2 : Locmap_t, tunneling_locmap_lessdef(ls1, ls2) → tunneling_locmap_lessdef(ltl_undef_regs(rl, ls1), \{result})",
      seq([@lists.list_induct_tac, rw([thm("ltl_undef_regs")]), meson(rules)]))
  }
  lemma("tunneling_locmap_getpair_lessdef",
    "∀ p : Rpair[Loc], ∀ ls1 : Locmap_t, ∀ ls2 : Locmap_t, tunneling_locmap_lessdef(ls1, ls2) → val_lessdef(locmap_getpair(p, ls1), locmap_getpair(p, ls2))",
    seq([gen, cases_on("p", "Rpair[Loc]", "rpair"), rw([thm("locmap_getpair"), ld]), meson([thm("longofwords_lessdef")])]))
  lemma("tunneling_locmap_getpairs_lessdef",
    (
      $|∀ pl : List[Rpair[Loc]], ∀ ls1 : Locmap_t, ∀ ls2 : Locmap_t, tunneling_locmap_lessdef(ls1, ls2) →
      $| val_lessdef_list(MAP((p : Rpair[Loc]) => locmap_getpair(p, ls1), pl),
      $|   MAP((p : Rpair[Loc]) => locmap_getpair(p, ls2), pl))
    ),
    seq([@lists.list_induct_tac, rw([@lists.thm("MAP")]), meson([val_list, thm("tunneling_locmap_getpair_lessdef")])]))
  let words = [set_ld, thm("hiword_lessdef"), thm("loword_lessdef")]
  lemma("tunneling_locmap_setpair_lessdef",
    (
      $|∀ p : Rpair[Mreg], ∀ ls1 : Locmap_t, ∀ ls2 : Locmap_t, ∀ v1 : Val, ∀ v2 : Val,
      $| tunneling_locmap_lessdef(ls1, ls2) → val_lessdef(v1, v2) →
      $| tunneling_locmap_lessdef(locmap_setpair(p, v1, ls1), locmap_setpair(p, v2, ls2))
    ),
    seq([gen, cases_on("p", "Rpair[Mreg]", "rpair"), rw([thm("locmap_setpair")]), meson(words)]))
  lemma("tunneling_locmap_setres_lessdef",
    (
      $|∀ res : Builtin_res[Mreg], ∀ ls1 : Locmap_t, ∀ ls2 : Locmap_t, ∀ v1 : Val, ∀ v2 : Val,
      $| tunneling_locmap_lessdef(ls1, ls2) → val_lessdef(v1, v2) →
      $| tunneling_locmap_lessdef(locmap_setres(res, v1, ls1), locmap_setres(res, v2, ls2))
    ),
    seq([@tactics.match_mp_tac(thm("builtin_res_induct")), strip, rw([thm("locmap_setres")]), meson(words)]))
  for (name, expression, params, hypotheses) in [
    ("locmap_undef_caller_save_regs", "ltl_undef_caller_save_regs", "", ""),
    ("call_regs", "ltl_call_regs", "", ""),
    ("return_regs", "ltl_return_regs", "∀ caller1 : Locmap_t, ∀ caller2 : Locmap_t, ", "tunneling_locmap_lessdef(caller1, caller2) → "),
  ] {
    let ret = name == "return_regs"
    let args1 = if ret { "caller1, ls1" } else { "ls1" }
    let args2 = if ret { "caller2, ls2" } else { "ls2" }
    lemma("tunneling_" + name + "_lessdef",
      "\{params}∀ ls1 : Locmap_t, ∀ ls2 : Locmap_t, \{hypotheses}tunneling_locmap_lessdef(ls1, ls2) → tunneling_locmap_lessdef(\{expression}(\{args1}), \{expression}(\{args2}))",
      seq([
        rw([ld, thm(expression)]), strip, cases_on("l", "Loc", "loc"),
        @tactics.try_tac(cases_on("a0", "Slot", "slot")),
        @tactics.repeat_tac(@class.cond_cases_tac), asm_rw([]), meson([lessdef]),
      ]))
  }
}

///|
fn prove_tunneling_simulation_endpoints() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = kildall_asm_rw
  let locs = thm("tunneling_locmap_lessdef")
  let constructors = tailcall_constructor_rules(["ltl_state"])
  let related = thm("tunneling_match_states_rules")
  let match_rules = @bool.conjuncts_rule(related).to_array()
  let nil = thm("list_forall2_nil_l")
  let nil_rule = @bool.conjunct1(thm("list_forall2_rules"))
  let lessdef = thm("val_lessdef_iff")
  let values = @ind_types.distinctness("val")
  lemma("tunneling_find_function_translated",
    tunneling_context + (
      $|(∀ ros : Sum[Mreg, Positive], ∀ ls : Locmap_t, ∀ tls : Locmap_t, ∀ fd : Ltl_fundef,
      $| tunneling_locmap_lessdef(ls, tls) → ltl_find_function(genv_globalenv(p), ros, ls) == SOME(fd) →
      $| ltl_find_function(genv_globalenv(tp), ros, tls) == SOME(tunneling_tunnel_fundef(fd)))
    ),
    seq([
      gen, @tactics.disch_then(matched => {
        let symbols = @drule.match_mp(thm("tunneling_symbols_preserved"))(matched)
        let functions = @drule.match_mp(thm("tunneling_functions_translated"))(matched)
        let pointers = @drule.match_mp(thm("tunneling_function_ptr_translated"))(matched)
        seq([
          gen, @tactics.thenl(cases_on("ros", "Sum[Mreg, Positive]", "sum"), @list.List([
            seq([
              rw([thm("ltl_find_function")]),
              @tactics.disch_then(locmap => @tactics.disch_then(found => {
                let reg = @kernel.rand(@equal.lhand(@kernel.concl(found)))
                let eq = @drule.match_mp(thm("genv_find_funct_inv"))(found)
                @tactics.choose_then(ptr => {
                  let loc = @kernel.rand(reg)
                  let same_value = @bool.spec(loc, @simp.rewrite_rule(@list.List([locs]))(locmap))
                  let same_value = @simp.rewrite_rule(@list.List([ptr, lessdef, values]))(same_value)
                  let target = @simp.rewrite_rule(@list.List([ptr]))(@drule.match_mp(functions)(found))
                  rw([@equal.sym(same_value), target])
                })(eq)
              })),
            ]),
            seq([
              rw([thm("ltl_find_function"), symbols]),
              kildall_split("genv_find_symbol(genv_globalenv((p : Ltl_program)), (a : Positive))", "option"),
              asm_rw([@ind_types.distinctness("option")]), @tactics.disch_tac,
              @tactics.disch_then(found => @tactics.accept_tac(@drule.match_mp(pointers)(found))),
            ]),
          ])),
        ])
      }),
    ]))
  lemma("tunneling_match_parent_locset",
    (
      $|∀ s : List[Ltl_stackframe], ∀ ts : List[Ltl_stackframe],
      $| list_forall2(tunneling_match_stackframes, s, ts) →
      $| tunneling_locmap_lessdef(ltl_parent_locset(s), ltl_parent_locset(ts))
    ),
    seq([
      gen, cases_on("s", "List[Ltl_stackframe]", "list"),
      rw([nil, thm("list_forall2_cons_l")]),
      @tactics.disch_then(@tactics.strip_assume_tac), subst_vars(),
      @tactics.try_tac(tailcall_assume_head("tunneling_match_stackframes",
        tailcall_inversion("tunneling_match_stackframes", []))),
      rw([thm("ltl_parent_locset")]),
      asm_rw([locs, thm("locmap_init"), lessdef]),
    ]))
  lemma("tunneling_transf_initial_states",
    tunneling_context + (
      $|(∀ s : Ltl_state, ltl_initial_state(p, s) →
      $| (∃ ts : Ltl_state, ltl_initial_state(tp, ts) && tunneling_match_states(s, ts)))
    ),
    seq([
      gen, @tactics.disch_then(h => {
        let matched = @simp.rewrite_rule(@list.List([thm("tunneling_match_prog")]))(h)
        let main = @drule.match_mp(thm("match_program_main"))(matched)
        let inits = @drule.match_mp(thm("genv_init_mem_transf"))(matched)
        let symbols = @drule.match_mp(thm("tunneling_symbols_preserved"))(h)
        let ptrs = @drule.match_mp(thm("tunneling_function_ptr_translated"))(h)
        seq([
          gen, @tactics.disch_then(tailcall_inversion("ltl_initial_state", [])),
          linearize_equation("genv_find_funct_ptr", ptr => {
            let translated = @drule.match_mp(ptrs)(ptr)
            let fd = @kernel.rand(@kernel.rand(@kernel.concl(translated)))
            let sig_rule = @bool.ispec(@kernel.rand(@kernel.rand(@kernel.concl(ptr))), thm("tunneling_sig_preserved"))
            linearize_equation("genv_init_mem", mem => {
              let memory = @kernel.rand(@kernel.rand(@kernel.concl(mem)))
              let ts = linearize_mk("Ltl_Callstate",
                [tm("(NIL : List[Ltl_stackframe])"), fd, tm("locmap_init(Vundef)"), memory])
              seq([
                @tactics.exists_tac(ts),
                @tactics.thenl(@tactics.conj_tac, @list.List([
                  seq([
                    @tactics.match_mp_tac(thm("ltl_initial_state_rules")),
                    @tactics.exists_tac(@kernel.rand(@equal.lhand(@kernel.concl(ptr)))),
                    asm_rw([main, symbols, translated, @drule.match_mp(inits)(mem), sig_rule]),
                  ]),
                  seq([@tactics.match_mp_tac(match_rules[4]),
                    asm_rw([nil_rule, locs, lessdef, thm("mem_extends_refl")])]),
                ])),
              ])
            })
          }),
        ])
      }),
    ]))
  lemma("tunneling_transf_final_states",
    (
      $|∀ s : Ltl_state, ∀ ts : Ltl_state, ∀ r : Word[32],
      $| tunneling_match_states(s, ts) → ltl_final_state(s, r) → ltl_final_state(ts, r)
    ),
    seq([
      gen, @tactics.disch_tac,
      @tactics.disch_then(tailcall_inversion("ltl_final_state", [])),
      tailcall_assume_head("tunneling_match_states", tailcall_inversion("tunneling_match_states", constructors)),
      tailcall_assume_head("list_forall2", h => seq([
        @tactics.subst1_tac(@simp.rewrite_rule(@list.List([nil]))(h)),
        @tactics.match_mp_tac(thm("ltl_final_state_rules")),
        tailcall_assume_head("tunneling_locmap_lessdef", ld => seq([
          @tactics.mp_tac(@bool.ispec(tm("map_rpair(R, loc_result(signature_main))"),
            @drule.match_mp(thm("tunneling_locmap_getpair_lessdef"))(ld))),
          asm_rw([lessdef, values]),
          @meson.asm_meson_tac(@list.List([])),
        ])),
      ])),
    ]))
}

///|
fn prove_tunneling_step() -> Unit raise {
  let tm = @common.tm
  let mk = linearize_mk
  let args = linearize_args
  let spec = (terms : Array[@kernel.Term], theorem : @kernel.Thm) =>
    @bool.ispecl(@list.List(terms), theorem)
  let rewrite = (rules : Array[@kernel.Thm], theorem : @kernel.Thm) =>
    @simp.rewrite_rule(@list.List(rules))(theorem)
  let steps = @bool.conjuncts_rule(thm("ltl_step_rules")).to_array()
  let state_rules = @bool.conjuncts_rule(thm("tunneling_match_states_rules")).to_array()
  let match_frame = thm("tunneling_match_stackframes_rules")
  let cons_stack = @bool.conjunct2(thm("list_forall2_rules"))
  let match_name = "tunneling_match_states"
  let construct = tailcall_constructor_rules(["ltl_state", "ltl_instruction", "list", "fundef", "val"])
  let invert_match = tailcall_inversion(match_name, construct)
  let code_rules = [
    thm("tunneling_tunneled_block"), thm("tunneling_tunnel_block"), @lists.thm("MAP"),
    thm("tunneling_tunnel_instr"), thm("tunneling_branch_target"),
  ]
  let function_rules = [
    thm("tunneling_tunnel_function"), thm("ltl_fn_entrypoint"), thm("ltl_fn_stacksize"),
    thm("ltl_fn_code"), thm("tunneling_tunnel_fundef"), thm("transf_fundef"),
  ]
  let measure_rules = [thm("tunneling_measure")]
  let lessdef = thm("tunneling_locmap_lessdef")
  let branch = (f : @kernel.Term, p : @kernel.Term) => mk("tunneling_branch_target", [f, p])
  let block = (f : @kernel.Term, b : @kernel.Term) => mk("tunneling_tunneled_block", [f, b])
  let with_states = (next : (Array[@kernel.Term], Array[@kernel.Term], Array[@kernel.Term], @tactics.Goal) -> @tactics.Goalstate raise) =>
    @tactics.use_then("source", h => @tactics.use_then("target", ht => g => {
      let source = args(@kernel.concl(h))
      next(args(source[1]), args(source[3]), args(args(@kernel.concl(ht))[1]), g)
    }))
  let equation = (g : @tactics.Goal, name : String) => {
    for (_, h) in g.0 {
      if (tailcall_head(name, @equal.lhand(@kernel.concl(h))) catch { _ => false }) {
        return h
      }
    }
    raise Failure("missing equation for " + name)
  }
  let assumption = (g : @tactics.Goal, name : String) => {
    for (_, h) in g.0 {
      if tailcall_head(name, @kernel.concl(h)) { return h }
    }
    raise Failure("missing " + name)
  }
  let from = "ltl_step(genv_globalenv(p), s1, t, s2)"
  let related = (s : String, u : String) => "tunneling_match_states(\{s}, \{u})"
  lemma("tunneling_tunnel_step_correct", tunneling_context + (
    $|(∀ s1 : Ltl_state, ∀ t : List[Event], ∀ s2 : Ltl_state, \{from} →
    $| (∀ u1 : Ltl_state, \{related("s1", "u1")} →
    $| (∃ u2 : Ltl_state, ltl_step(genv_globalenv(tp), u1, t, u2) && \{related("s2", "u2")}) ||
    $| (tunneling_measure(s2) < tunneling_measure(s1) && t == NIL && \{related("s2", "u1")})))
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_then(matched => {
        let match_args = args(@kernel.concl(matched))
        let ge = mk("genv_globalenv", [match_args[0]])
        let tge = mk("genv_globalenv", [match_args[1]])
        let symbols = @drule.match_mp(thm("tunneling_symbols_preserved"))(matched)
        let senv = @drule.match_mp(thm("tunneling_senv_preserved"))(matched)
        let find_function = @drule.match_mp(thm("tunneling_find_function_translated"))(matched)
        let transport_call = (call : @kernel.Thm) => {
          let a = args(@kernel.concl(call))
          let rule = spec([a[0]] + args(@kernel.concl(senv)), thm("external_call_symbols_preserved"))
          @bool.mp(spec(a[2:].to_owned(), @bool.mp(rule, senv)), call)
        }
        let extend_call = (call : @kernel.Thm, mem : @kernel.Term, operands : @kernel.Term,
          extends : @kernel.Thm, less : @kernel.Thm) =>
          tunneling_apply("external_call_mem_extends", args(@kernel.concl(call)) + [mem, operands],
            [call, extends, less])
        let reglist = (operands : @kernel.Term, ls : @kernel.Term, tls : @kernel.Term, ld : @kernel.Thm) =>
          tunneling_apply("tunneling_reglist_lessdef", [operands, ls, tls], [ld])
        let undef = (clobber : @kernel.Term, ld : @kernel.Thm, kept : Bool) =>
          tunneling_apply(if kept { "tunneling_locmap_undef_regs_lessdef" } else { "tunneling_locmap_undef_regs_lessdef_1" },
            [clobber] + args(@kernel.concl(ld)), [ld])
        let put = (loc : @kernel.Term, vle : @kernel.Thm, ld : @kernel.Thm) =>
          tunneling_apply("tunneling_locmap_set_lessdef",
            args(@kernel.concl(ld)) + args(@kernel.concl(vle)) + [loc], [ld, vle])
        let loc = (l : @kernel.Term, ld : @kernel.Thm) =>
          @bool.spec(l, rewrite([lessdef], ld))
        let target_map = (ld : @kernel.Thm) => @kernel.rand(@kernel.concl(ld))
        let exact : (String, @kernel.Thm) -> @tactics.Tactic = (label, fact) => g => {
          @tactics.accept_tac(fact)(g) catch {
            _ => raise Failure(label + ": " + @common.show(g.1) + "\n  have " + @common.show(@kernel.concl(fact)))
          }
        }
        let state = (index : Int, facts : Array[@kernel.Thm], rewrites : Array[@kernel.Thm]) =>
          (g : @tactics.Goal) => {
            let premises = unusedglob_conjoin(facts)
            if index == 0 {
              // Specialize at the source PC before rewriting its representative.
              let endpoints = args(g.1)
              let source = args(endpoints[0])
              let target = args(endpoints[1])
              let rule = spec([source[0], source[4], source[5], target[0], source[2], source[1],
                source[3], target[4], target[5]], state_rules[0])
              let related = @bool.mp(rule, premises)
              return seq([rw(rewrites), exact("matching states", rewrite(rewrites, related))])(g)
            }
            seq([rw(rewrites), @tactics.match_mp_tac(rewrite(rewrites, state_rules[index])),
              exact("matching premises", rewrite(rewrites, premises))])(g)
          }
        let apply_step = (index : Int, params : Array[@kernel.Term], facts : Array[@kernel.Thm]) => {
          let rule = spec([tge] + params, steps[index])
          if facts.is_empty() { return rule }
          let prem = unusedglob_conjoin(facts)
          @bool.mp(rule, prem) catch {
            _ => raise Failure("target step " + index.to_string() + ": " +
              @common.show(@basics.dest_imp(@kernel.concl(rule)).0) + "\n  have " + @common.show(@kernel.concl(prem)))
          }
        }
        let run = (step : @kernel.Thm, index : Int, facts : Array[@kernel.Thm], rules : Array[@kernel.Thm]) =>
          seq([
            @tactics.disj1_tac, @tactics.exists_tac(@kernel.rand(@kernel.concl(step))),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([rw(code_rules + function_rules + rules),
                exact("target transition", rewrite(code_rules + function_rules + rules, step))]),
              state(index, facts, code_rules + function_rules + rules),
            ])),
          ])
        let num_le = @kernel.rator(@kernel.rator(tm("0 <= 1")))
        let max_bound : @tactics.Tactic = g => {
          // The selected arm of MAX supplies its comparison as an assumption.
          let comparisons = []
          for (_, h) in g.0 {
            let formula = @kernel.concl(h)
            let inner = if @basics.is_neg(formula) { @basics.dest_neg(formula) } else { formula }
            if @basics.aconv(@basics.strip_comb(inner).0, num_le) {
              comparisons.push(@tactics.mp_tac(h))
            }
          }
          comparisons.push(g => @tactics.accept_tac(@int.arith_rule(g.1))(g))
          seq(comparisons)(g)
        }
        let stutter = (index : Int, facts : Array[@kernel.Thm], bounds : Array[@kernel.Thm], rules : Array[@kernel.Thm]) =>
          seq([
            @tactics.disj2_tac, @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([rw(measure_rules + rules), @tactics.repeat_tac(@class.cond_cases_tac),
                @tactics.every(@list.List(bounds.map(h => @tactics.mp_tac(h)))),
                max_bound]),
              seq([rw([]), state(index, facts, code_rules + function_rules + rules)]),
            ])),
          ])
        let core = (g : @tactics.Goal) => [
          assumption(g, "list_forall2"), assumption(g, "tunneling_locmap_lessdef"), assumption(g, "mem_extends"),
        ]
        let evaluate = (rule : Int, before : Array[@kernel.Term], target : Array[@kernel.Term], g : @tactics.Goal,
          next : @tactics.ThmTactic) => {
          let instr = args(args(before[3])[0])
          let op_index = if rule == 1 { 0 } else { 1 }
          let name = if rule == 1 { "eval_operation" } else { "eval_addressing" }
          let eq = equation(g, name)
          let result = @kernel.rand(@kernel.rand(@kernel.concl(eq)))
          let vl = mk("ltl_reglist", [before[4], instr[op_index + 1]])
          let tvl = mk("ltl_reglist", [target[4], instr[op_index + 1]])
          let facts = core(g)
          let list_ld = reglist(instr[op_index + 1], before[4], target[4], facts[1])
          let lifted = if rule == 1 {
            tunneling_apply(name + "_lessdef", [ge, before[2], before[5], target[5], instr[0], vl, tvl, result],
              [list_ld, facts[2], eq])
          } else {
            tunneling_apply(name + "_lessdef", [ge, before[2], instr[1], vl, tvl, result], [list_ld, eq])
          }
          @tactics.choose_then(next)(lifted)
        }
        let project_eval = (name : String, evaluation : @kernel.Thm) => {
          let operands = args(@equal.lhand(@kernel.concl(evaluation)))
          let law = @drule.match_mp(thm(name + "_preserved"))(symbols)
          rewrite([@equal.sym(spec(operands[1:].to_owned(), law))], evaluation)
        }
        let operand = (fact : @kernel.Thm) => @kernel.rand(@kernel.rand(@kernel.concl(fact)))
        let body_step = (rule : Int) => with_states((before, _, target, g) => {
          let parts = args(before[3])
          let instr = args(parts[0])
          let tail = block(before[1], parts[1])
          let facts = core(g)
          let prefix = target[:3].to_owned()
          let reg = (r : @kernel.Term) => mk("R", [r])
          let tls = target[4]
          let m = before[5]
          let tmem = target[5]
          let unchanged = (ld : @kernel.Thm) => [facts[0], ld, facts[2]]
          match rule {
            1 => evaluate(1, before, target, g, result => {
              let eval = @bool.conjunct1(result)
              let new_loc = put(reg(instr[2]), @bool.conjunct2(result),
                undef(mk("destroyed_by_op", [instr[0]]), facts[1], true))
              run(apply_step(1, prefix + instr + [tail, tls, tmem, operand(eval), target_map(new_loc)],
                [project_eval("eval_operation", eval), @kernel.refl(target_map(new_loc))]), 1, unchanged(new_loc), [])
            })(g)
            2 => evaluate(2, before, target, g, result => {
              let eval = @bool.conjunct1(result)
              let load = equation(g, "mem_loadv")
              let load_args = args(@equal.lhand(@kernel.concl(load)))
              let extended = tunneling_apply("mem_loadv_extends",
                [instr[0], m, tmem, load_args[2], operand(eval), operand(load)],
                [facts[2], load, @bool.conjunct2(result)])
              @tactics.choose_then(loaded => {
                let read = @bool.conjunct1(loaded)
                let new_loc = put(reg(instr[3]), @bool.conjunct2(loaded),
                  undef(mk("destroyed_by_load", [instr[0], instr[1]]), facts[1], true))
                run(apply_step(2, prefix + instr + [tail, tls, tmem, operand(eval), operand(read), target_map(new_loc)],
                  [project_eval("eval_addressing", eval), read, @kernel.refl(target_map(new_loc))]), 1, unchanged(new_loc), [])
              })(extended)
            })(g)
            3 | 4 => {
              let slot = if rule == 3 { mk("S", instr[:3].to_owned()) } else { mk("S", instr[1:].to_owned()) }
              let (src, dst, destroy) = if rule == 3 {
                (slot, reg(instr[3]), mk("ltl_destroyed_by_getstack", [instr[0]]))
              } else {
                (reg(instr[0]), slot, mk("destroyed_by_setstack", [instr[3]]))
              }
              let new_loc = put(dst, loc(src, facts[1]), undef(destroy, facts[1], true))
              run(apply_step(rule, prefix + instr + [tail, tls, tmem, target_map(new_loc)],
                [@kernel.refl(target_map(new_loc))]), 1, unchanged(new_loc), [])(g)
            }
            5 => evaluate(5, before, target, g, result => {
              let eval = @bool.conjunct1(result)
              let store = equation(g, "mem_storev")
              let a = args(@equal.lhand(@kernel.concl(store)))
              let val_ld = loc(reg(instr[3]), facts[1])
              let extended = tunneling_apply("mem_storev_extends",
                [instr[0], m, tmem, a[2], a[3], operand(store), operand(eval), target_map(val_ld)],
                [facts[2], store, @bool.conjunct2(result), val_ld])
              @tactics.choose_then(stored => {
                let write = @bool.conjunct1(stored)
                let new_loc = undef(mk("destroyed_by_store", [instr[0], instr[1]]), facts[1], true)
                run(apply_step(5, prefix + instr + [tail, tls, tmem, operand(eval), target_map(new_loc), operand(write)],
                  [project_eval("eval_addressing", eval), write, @kernel.refl(target_map(new_loc))]),
                  1, [facts[0], new_loc, @bool.conjunct2(stored)], [])
              })(extended)
            })(g)
            _ => raise Failure("expected an operation, load, stack access, or store")
          }
        })
        let find = (g : @tactics.Goal, ld : @kernel.Thm) => {
          let found = equation(g, "ltl_find_function")
          let fd = operand(found)
          let ros = args(@equal.lhand(@kernel.concl(found)))[1]
          @bool.mp(@bool.mp(spec([ros] + args(@kernel.concl(ld)) + [fd], find_function), ld), found)
        }
        let free = (g : @tactics.Goal, mem : @kernel.Term, ext : @kernel.Thm) => {
          let freed = equation(g, "mem_free")
          let a = args(@equal.lhand(@kernel.concl(freed)))
          tunneling_apply("mem_free_parallel_extends", [a[0], mem] + a[1:].to_owned() + [operand(freed)], [ext, freed])
        }
        let call = with_states((before, after, target, g) => {
          let c = core(g)
          let fun_eq = find(g, c[1])
          let fd = operand(fun_eq)
          let sig_eq = @bool.ispec(@kernel.rand(fd), thm("tunneling_sig_preserved"))
          let src_frame = args(args(after[0])[0])
          let tgt_frame = [target[1], target[2], target[4], block(before[1], src_frame[3])]
          let push = apply_step(6, target[:3].to_owned() + args(args(before[3])[0]) +
            [tgt_frame[3], target[4], target[5], fd], [fun_eq, sig_eq])
          let tf = mk("Ltl_Stackframe", tgt_frame)
          let head = @bool.mp(spec([src_frame[2], src_frame[1], tgt_frame[2], src_frame[0], src_frame[3]], match_frame), c[1])
          let stack = mk("list_forall2", [tm("tunneling_match_stackframes"), after[0],
            mk("CONS", [tf, target[0]])])
          let push_frame = seq([
            @tactics.assume_tac(head),
            @tactics.subgoal_then(stack, th => @tactics.assume_tac(th)),
          ])
          @tactics.thenl(push_frame, @list.List([
            seq([@tactics.match_mp_tac(cons_stack), @tactics.accept_tac(@bool.conj(head, c[0]))]),
            g => run(push, 4, [tunneling_fact(g, stack), c[1], c[2]], [])(g),
          ]))(g)
        })
        let leave = (is_tail : Bool) => with_states((before, _, target, g) => {
          let c = core(g)
          let parent = tunneling_apply("tunneling_match_parent_locset", [before[0], target[0]], [c[0]])
          let ld = tunneling_apply("tunneling_return_regs_lessdef",
            args(@kernel.concl(parent)) + [before[4], target[4]], [parent, c[1]])
          let stack = @kernel.rand(@kernel.rator(target[2]))
          let tail = block(before[1], args(before[3])[1])
          @tactics.choose_then(result => {
            let freed = @bool.conjunct1(result)
            let premises = [c[0], ld, @bool.conjunct2(result)]
            let prefix = [target[0], target[1], stack]
            let expected = @basics.mk_eq(
              mk("mem_free", [target[5], stack, tm("int_of_num(0)"), mk("ltl_fn_stacksize", [target[1]])]),
              mk("SOME", [operand(freed)]))
            let freestep = @kernel.eq_mp(@equal.sym(@simp.rewrite_conv(@list.List(function_rules))(expected)), freed)
            if is_tail {
              let func = find(g, ld)
              let fd = operand(func)
              let changed = @bool.ispec(@kernel.rand(fd), thm("tunneling_sig_preserved"))
              run(apply_step(7, prefix + args(args(before[3])[0]) +
                [tail, target[4], target[5], fd, target_map(ld), operand(freed)],
                [@kernel.refl(target_map(ld)), func, changed, freestep]),
                4, premises, [])
            } else {
              run(apply_step(12, prefix + [tail, target[4], target[5], operand(freed)], [freestep]), 5, premises, [])
            }
          })(free(g, target[5], c[2]))(g)
        })
        let builtin = with_states((before, _, target, g) => {
          let facts = core(g)
          let eval = assumption(g, "eval_builtin_args")
          let e = args(@kernel.concl(eval))
          let law = tunneling_apply("eval_builtin_args_lessdef", [e[0], e[1], target[4], e[2], e[3], target[5]],
            [rewrite([lessdef], facts[1]), facts[2]])
          let instr = args(args(before[3])[0])
          let tail = block(before[1], args(before[3])[1])
          let call = assumption(g, "external_call")
          @tactics.choose_then(values => {
            let va = @bool.conjunct1(values)
            let operands = @kernel.rand(@kernel.concl(va))
            let extended = extend_call(call, target[5], operands, facts[2], @bool.conjunct2(values))
            @tactics.choose_then(@tactics.choose_then(answer => {
              let derived = @bool.conjuncts_rule(answer).to_array()
              let eval_rule = @drule.match_mp(thm("eval_builtin_args_preserved"))(symbols)
              let target_eval = @bool.mp(spec(args(@kernel.concl(va))[1:].to_owned(), eval_rule), va)
              let prepared = undef(mk("destroyed_by_builtin", [instr[0]]), facts[1], true)
              let new_loc = tunneling_apply("tunneling_locmap_setres_lessdef",
                [instr[2]] + args(@kernel.concl(prepared)) + args(@kernel.concl(derived[1])),
                [prepared, derived[1]])
              let c = args(@kernel.concl(derived[0]))
              run(apply_step(8, target[:3].to_owned() + instr +
                [tail, target[4], target[5], operands, c[4], c[5], target_map(new_loc), c[6]],
                [target_eval, transport_call(derived[0]), @kernel.refl(target_map(new_loc))]),
                1, [facts[0], new_loc, derived[2]], [])
            }))(extended)
          })(@bool.mp(spec([e[4], e[5]], law), eval))(g)
        })
        let start = with_states((before, after, target, g) => {
          let facts = core(g)
          let code = equation(g, "ptree_get")
          let f = before[1]
          let pc = before[3]
          let bb = after[3]
          let canonical = @basics.mk_eq(branch(f, pc), pc)
          let recorded = rewrite([code], tunneling_apply("tunneling_record_gotos_correct", [f, pc], []))
          let enter = (direct : @kernel.Thm) => {
            let fcode = mk("ltl_fn_code", [target[1]])
            let expected = @basics.mk_eq(mk("ptree_get", [pc, fcode]), mk("SOME", [block(f, bb)]))
            let rules = function_rules + code_rules + [thm("ptree_gmap1"), code, thm("option_map")]
            let equality = @simp.rewrite_conv(@list.List(rules))(expected)
            let target_code = @kernel.eq_mp(@equal.sym(equality), @bool.thm("TRUTH"))
            run(apply_step(0, target[:3].to_owned() + [pc, target[4], target[5], block(f, bb)],
              [target_code]), 1, facts, [direct, rewrite(code_rules, direct)])
          }
          @tactics.thenl(@class.asm_cases_tac(canonical), @list.List([
            @tactics.find_assum(enter, canonical),
            @tactics.find_assum(no_entry => seq([
              @tactics.mp_tac(recorded), tunneling_cases_block(bb), rw([]),
              rw([no_entry]), @tactics.repeat_tac(@tactics.strip_tac),
              h => {
                let src = args(args(@kernel.concl(
                  h.0.iter().find_first(pair => pair.0 == "source").unwrap().1))[3])
                let op = args(src[3])[0]
                let ins = args(op)
                let successor = (p : @kernel.Term) => branch(f, p)
                let class_fact = (p : @kernel.Term) => tunneling_fact(h, @basics.mk_eq(branch(f, pc), successor(p)))
                let count = (p : @kernel.Term) => mk("tunneling_count_gotos", [f, p])
                let short = (p : @kernel.Term) => tunneling_fact(h, @basics.mk_icomb(
                  @basics.mk_icomb(@kernel.rator(@kernel.rator(tm("0 < 1"))), count(p)), count(pc)))
                if tailcall_head("Lbranch", op) {
                  let same = rewrite(code_rules, class_fact(ins[0]))
                  stutter(2, facts, [short(ins[0])], [same])(h)
                } else {
                  let first = class_fact(ins[2])
                  let second = class_fact(ins[3])
                  let same = @kernel.trans(@equal.sym(first), second)
                  stutter(3, facts + [rewrite(code_rules, same)], [short(ins[2]), short(ins[3])],
                    [rewrite(code_rules, first)])(h)
                }
              },
            ]), @bool.mk_neg(canonical)),
          ]))(g)
        })
        let jump = (eliminated : Bool) => with_states((before, after, target, g) => {
          let facts = core(g)
          let dest = branch(before[1], after[3])
          if eliminated { return stutter(0, facts, [], [])(g) }
          let tail = block(before[1], args(before[3])[1])
          run(apply_step(9, target[:3].to_owned() + [dest, tail, target[4], target[5]], []),
            0, facts, [])(g)
        })
        let conditional = (eliminated : Bool) => with_states((before, _, target, g) => {
          let instr = args(args(before[3])[0])
          let facts = core(g)
          let b1 = branch(before[1], instr[2])
          let b2 = branch(before[1], instr[3])
          let same = @basics.mk_eq(b1, b2)
          let eval = equation(g, "eval_condition")
          let flag = operand(eval)
          let destroy = mk("destroyed_by_cond", [instr[0]])
          let tail = block(before[1], args(before[3])[1])
          let chosen = (take_first : Bool, condition : @kernel.Thm) => {
            let node = if take_first { b1 } else { b2 }
            let reduced = rewrite(code_rules, condition)
            if eliminated {
              let edge = rewrite(code_rules, tunneling_fact(g, same))
              return stutter(0, [facts[0], undef(destroy, facts[1], false), facts[2]], [], [reduced, edge])
            }
            let collapses = (equal : @kernel.Thm) => run(
              apply_step(9, target[:3].to_owned() + [b1, tail, target[4], target[5]], []),
              0, [facts[0], undef(destroy, facts[1], false), facts[2]], [rewrite(code_rules, equal), reduced])
            let keeps = (different : @kernel.Thm) => {
              let vl = mk("ltl_reglist", [before[4], instr[1]])
              let tvl = mk("ltl_reglist", [target[4], instr[1]])
              let ev = tunneling_apply("eval_condition_lessdef",
                [before[5], target[5], instr[0], vl, tvl, flag],
                [reglist(instr[1], before[4], target[4], facts[1]), facts[2], eval])
              let ld = undef(destroy, facts[1], true)
              let if_node = @class.mk_cond(flag, b1, b2)
              let choose = @kernel.eq_mp(@equal.sym(@simp.rewrite_conv(@list.List([condition]))(
                @basics.mk_eq(node, if_node))), @bool.thm("TRUTH"))
              run(apply_step(10, target[:3].to_owned() + instr[:2].to_owned() + [b1, b2, tail,
                target[4], flag, node, target_map(ld), target[5]],
                [ev, choose, @kernel.refl(target_map(ld))]), 0, [facts[0], ld, facts[2]],
                [rewrite(code_rules, different), reduced])
            }
            @tactics.thenl(@class.asm_cases_tac(same), @list.List([
              @tactics.find_assum(collapses, same),
              @tactics.find_assum(keeps, @bool.mk_neg(same)),
            ]))
          }
          @tactics.thenl(@class.asm_cases_tac(flag), @list.List([
            @tactics.find_assum(h => chosen(true, h), flag),
            @tactics.find_assum(h => chosen(false, h), @bool.mk_neg(flag)),
          ]))(g)
        })
        let jumptable = with_states((before, after, target, g) => {
          let facts = core(g)
          let instr = args(args(before[3])[0])
          let tail = block(before[1], args(before[3])[1])
          let register = mk("R", [instr[0]])
          let table = equation(g, "list_nth_z")
          let index = @kernel.rand(@equal.lhand(@kernel.concl(table)))
          let n = @kernel.rand(index)
          let int = mk("Vint", [n])
          let value = tunneling_fact(g, @basics.mk_eq(@basics.mk_icomb(before[4], register), int))
          let value = @equal.sym(rewrite([value, thm("val_lessdef_iff"), @ind_types.distinctness("val")], loc(register, facts[1])))
          let mapper = mk("unionfind_ptree_repr", [mk("tunneling_record_gotos", [before[1]])])
          let mapped = mk("MAP", [mapper, instr[1]])
          let node = @basics.mk_icomb(mapper, after[3])
          let expected = @basics.mk_eq(mk("list_nth_z", [mapped, index]), mk("SOME", [node]))
          let lookup = @kernel.eq_mp(@equal.sym(@simp.rewrite_conv(@list.List(
            [thm("list_nth_z_map"), table, thm("option_map")]))(expected)), @bool.thm("TRUTH"))
          let ld = undef(tm("destroyed_by_jumptable"), facts[1], true)
          run(apply_step(11, target[:3].to_owned() + [instr[0], mapped, tail, target[4], target[5], n, node,
            target_map(ld)], [value, lookup, @kernel.refl(target_map(ld))]), 0, [facts[0], ld, facts[2]], [])(g)
        })
        let internal = with_states((before, _, target, g) => {
          let facts = core(g)
          let alloc = equation(g, "mem_alloc")
          let input = args(@equal.lhand(@kernel.concl(alloc)))
          let output = args(@kernel.rand(@kernel.concl(alloc)))
          let func = @kernel.rand(before[1])
          let tfn = mk("tunneling_tunnel_function", [func])
          let extended = tunneling_apply("extcall_alloc_extends", [input[0], target[3], input[1], input[2]] + output,
            [facts[2], alloc])
          @tactics.choose_then(allocated => {
            let mem_eq = @bool.conjunct1(allocated)
            let target_memory = args(@kernel.rand(@kernel.concl(mem_eq)))[0]
            let expected = @basics.mk_eq(mk("mem_alloc", [target[3], input[1], mk("ltl_fn_stacksize", [tfn])]),
              @kernel.rand(@kernel.concl(mem_eq)))
            let allocation = @kernel.eq_mp(@equal.sym(@simp.rewrite_conv(@list.List(function_rules))(expected)), mem_eq)
            let passed = tunneling_apply("tunneling_call_regs_lessdef", [before[2], target[2]], [facts[1]])
            let ld = undef(tm("destroyed_at_function_entry"), passed, true)
            run(apply_step(13, [target[0], tfn, target[2], target[3], target_memory, output[1], target_map(ld)],
              [allocation, @kernel.refl(target_map(ld))]), 0, [facts[0], ld, @bool.conjunct2(allocated)], [])
          })(extended)(g)
        })
        let external = with_states((before, _, target, g) => {
          let facts = core(g)
          let call = assumption(g, "external_call")
          let ef = @kernel.rand(before[1])
          let sg = mk("ef_sig", [ef])
          let operands = tunneling_apply("tunneling_locmap_getpairs_lessdef",
            [mk("loc_arguments", [sg]), before[2], target[2]], [facts[1]])
          let transferred = extend_call(call, target[3], target_map(operands), facts[2], operands)
          @tactics.choose_then(@tactics.choose_then(answer => {
            let result = @bool.conjuncts_rule(answer).to_array()
            let c = args(@kernel.concl(result[0]))
            let dropped = tunneling_apply("tunneling_locmap_undef_caller_save_regs_lessdef",
              [before[2], target[2]], [facts[1]])
            let ld = tunneling_apply("tunneling_locmap_setpair_lessdef",
              [mk("loc_result", [sg])] + args(@kernel.concl(dropped)) + args(@kernel.concl(result[1])),
              [dropped, result[1]])
            run(apply_step(14, [target[0], ef, c[4], c[2], c[5], target[2], target[3], target_map(ld), c[6]],
              [@kernel.refl(c[2]), transport_call(result[0]), @kernel.refl(target_map(ld))]),
              5, [facts[0], ld, result[2]], [])
          }))(transferred)(g)
        })
        let resume_call = seq([
          tailcall_assume_head("list_forall2", stack =>
            @tactics.strip_assume_tac(rewrite([thm("list_forall2_cons_l")], stack))),
          subst_vars(),
          tailcall_assume_head("tunneling_match_stackframes",
            tailcall_inversion("tunneling_match_stackframes", [@ind_types.injectivity("ltl_stackframe")])),
          with_states((_, after, target, g) => {
            let saved = args(args(target[0])[0])
            let rest = args(target[0])[1]
            let stack = mk("list_forall2", [tm("tunneling_match_stackframes"), after[0], rest])
            let regs = mk("tunneling_locmap_lessdef", [after[4], target[1]])
            run(apply_step(15, saved + [rest, target[1], target[2]], []), 1,
              [tunneling_fact(g, stack), tunneling_fact(g, regs), assumption(g, "mem_extends")], [])(g)
          }),
        ])
        let cases = [
          start, body_step(1), body_step(2), body_step(3), body_step(4), body_step(5),
          call, leave(true), builtin, jump(false), conditional(false), jumptable, leave(false),
          internal, external, resume_call,
        ]
        let invert_target = @tactics.disch_then(h => seq([
          @tactics.label_tac("target", h), invert_match(h),
        ]))
        seq([
          @tactics.repeat_tac(@tactics.gen_tac),
          @tactics.disch_then(h => seq([
            @tactics.label_tac("source", h),
            @tactics.thenl(tailcall_inversion("ltl_step", [])(h),
              @list.List(cases.mapi((i, tactic) => g => {
                let solve = match i {
                  9 => @tactics.thenl(invert_target, @list.List([jump(false), jump(true)]))
                  10 => @tactics.thenl(invert_target, @list.List([conditional(false), conditional(true)]))
                  _ => seq([invert_target, tactic])
                }
                seq([@tactics.gen_tac, solve])(g) catch {
                  error => raise Failure("LTL step rule " + i.to_string() + ": " + error.to_string())
                }
              }))),
          ])),
        ])
      }),
    ]))
}

///|
fn prove_tunneling_program_correct() -> Unit raise {
  let tm = @common.tm
  let unfold = [
    thm("ltl_semantics"), thm("smallstep_semantics"), thm("smallstep_semantics_gen"),
    thm("smallstep_run"), thm("smallstep_initial_state"), thm("smallstep_final_state"),
    thm("smallstep_step"), thm("smallstep_globalenv"), thm("smallstep_symbolenv"), thm("e0"),
  ]
  let diagram = @bool.ispecl(@list.List([
    tm("ltl_semantics((p : Ltl_program))"), tm("ltl_semantics((tp : Ltl_program))"),
    tm("tunneling_match_states"),
  ]), thm("smallstep_forward_simulation_opt"))
  lemma("tunneling_transf_program_correct",
    tunneling_context + "smallstep_forward_simulation(ltl_semantics(p), ltl_semantics(tp))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_then(h => {
        let senv = @simp.rewrite_rule(@list.List([thm("senv_equiv")]))(
          @drule.match_mp(thm("tunneling_senv_preserved"))(h))
        let public_symbols = @bool.conjunct1(@bool.conjunct2(senv))
        let initial = @drule.match_mp(thm("tunneling_transf_initial_states"))(h)
        let steps = @drule.match_mp(thm("tunneling_tunnel_step_correct"))(h)
        let mut applied = @simp.rewrite_rule(@list.List(unfold))(diagram)
        for premise in [public_symbols, initial, thm("tunneling_transf_final_states")] {
          applied = @drule.match_mp(applied)(premise)
        }
        let measured = @bool.ispec(tm("tunneling_measure"), applied)
        seq([rw(unfold), @tactics.accept_tac(@drule.match_mp(measured)(steps))])
      }),
    ]))
}

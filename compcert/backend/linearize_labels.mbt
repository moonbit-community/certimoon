// CompCert's backend/Linearizeproof.v (v3.18), label and suffix properties.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. The local suffix inversions and the label-test equivalence
// express Coq's inversions and is_label_correct as rewrite rules.

///|
fn define_linearize_labels() -> Unit raise {
  def("linearize_unique_labels",
    (
      #|(linearize_unique_labels : (Linear_code) -> Bool)(NIL) == T &&
      #|linearize_unique_labels(CONS(i, c)) == (match i {
      #|  Linear_Llabel(lbl) => !MEM(Linear_Llabel(lbl), c) && linearize_unique_labels(c);
      #|  other => linearize_unique_labels(c)
      #|})
    ))
}

///|
fn prove_linearize_label_lookup() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = kildall_asm_rw
  let find = thm("linear_find_label")
  let is_label = thm("linear_is_label")
  let add = thm("linearize_add_branch")
  let block = thm("linearize_linearize_block")
  let body = thm("linearize_linearize_body")
  let node = thm("linearize_linearize_node")
  let opt = tailcall_constructor_rules(["option"])
  let mem = @lists.thm("MEM")
  let lin_cases = cases_on("h", "Linear_instruction", "linear_instruction")
  let ltl_cases = cases_on("h", "Ltl_instruction", "ltl_instruction")
  let instr = tailcall_constructor_rules(["linear_instruction"]) +
    [@equal.gsym(@ind_types.distinctness("linear_instruction"))]
  let labels = thm("linearize_unique_labels")
  let tails = @bool.conjuncts_rule(thm("is_tail_rules")).to_array()
  let tail_cases = thm("is_tail_cases")
  let suffix = () => {
    let k = tm("(k : Linear_code)")
    let cons = tm("CONS((i : Linear_instruction), (c : Linear_code))")
    let cases = @bool.ispecl(@list.List([k, cons]), tail_cases)
    let cases = @simp.rewrite_rule(@list.List([@ind_types.injectivity("list")]))(cases)
    @tactics.prove(
      tm("∀ k : Linear_code, ∀ i : Linear_instruction, ∀ c : Linear_code, is_tail(k, CONS(i, c)) == (CONS(i, c) == k || is_tail(k, c))"),
      seq([
        gens,
        @tactics.conv_tac(@equal.rator_conv(@equal.rand_conv(@simp.once_rewrite_conv(@list.List([cases]))))),
        op_meson([]),
      ]))
  }
  let label_test = () => @tactics.prove(
    tm("∀ lbl : Positive, ∀ i : Linear_instruction, linear_is_label(lbl, i) == (i == Linear_Llabel(lbl))"),
    seq([
      gens,
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("(lbl : Positive)"), tm("(i : Linear_instruction)")]), thm("linear_is_label_correct"))),
      @class.cond_cases_tac, op_meson([]),
    ]))
  lemma("linearize_find_label_unique",
    "∀ lbl : Positive, ∀ c1 : Linear_code, ∀ c2 : Linear_code, ∀ c3 : Linear_code, is_tail(CONS(Linear_Llabel(lbl), c1), c2) → linearize_unique_labels(c2) → linear_find_label(lbl, c2) == SOME(c3) → c1 == c3",
    g => {
      let suffix = suffix()
      let label_test = label_test()
      seq([
        @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac,
        rw([find] + opt), gens,
        @tactics.thenl(@class.asm_cases_tac(tm("(h : Linear_instruction) == Linear_Llabel((lbl : Positive))")), @list.List([
          seq([
            asm_rw([suffix, labels, label_test, @ind_types.injectivity("list")] + opt),
            @tactics.disch_then(ht => @tactics.disch_then(hu =>
              @tactics.disj_cases_then2(
                same => seq([@tactics.assume_tac(same), asm_rw([])]),
                rest => {
                  let duplicate = @drule.match_mp(thm("is_tail_in"))(rest)
                  @tactics.contr_tac(@bool.mp(@bool.not_elim(@bool.conjunct1(hu)), duplicate))
                },
              )(ht),
            )),
          ]),
          seq([
            asm_rw([suffix, label_test, @ind_types.injectivity("list")]),
            @tactics.disch_tac,
            lin_cases, asm_rw([labels]), op_meson([]),
          ]),
        ])),
      ])(g)
    })
  lemma("linearize_find_label_add_branch",
    "∀ lbl : Positive, ∀ k : Linear_code, ∀ s : Positive, linear_find_label(lbl, linearize_add_branch(s, k)) == linear_find_label(lbl, k)",
    seq([rw([add]), gens, @class.cond_cases_tac, rw([find, is_label])]))
  let find_add = thm("linearize_find_label_add_branch")
  lemma("linearize_find_label_lin_block",
    "∀ lbl : Positive, ∀ k : Linear_code, ∀ b : Ltl_bblock, linear_find_label(lbl, linearize_linearize_block(b, k)) == linear_find_label(lbl, k)",
    seq([
      @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac, ltl_cases,
      asm_rw([block, find_add, find, is_label]),
      @class.cond_cases_tac, rw([find_add, find, is_label]),
    ]))
  lemma("linearize_linearize_body_cons",
    (
      #|∀ f : Ltl_function, ∀ pc : Positive, ∀ enum_nodes : List[Positive],
      #|linearize_linearize_body(f, CONS(pc, enum_nodes)) == (match ptree_get(pc, ltl_fn_code(f)) {
      #|  NONE => linearize_linearize_body(f, enum_nodes);
      #|  SOME(b) => CONS(Linear_Llabel(pc), linearize_linearize_block(b, linearize_linearize_body(f, enum_nodes)))
      #|})
    ),
    rw([body, thm("list_fold_right_eq"), node]))
  let body_cons = thm("linearize_linearize_body_cons")
  let code_split = kildall_split("ptree_get((h : Positive), ltl_fn_code((f : Ltl_function)))", "option")
  let find_block = thm("linearize_find_label_lin_block")
  lemma("linearize_find_label_lin_rec",
    (
      #|∀ f : Ltl_function, ∀ enum_nodes : List[Positive], ∀ pc : Positive, ∀ b : Ltl_bblock,
      #|MEM(pc, enum_nodes) → ptree_get(pc, ltl_fn_code(f)) == SOME(b) →
      #|(∃ k : Linear_code, linear_find_label(pc, linearize_linearize_body(f, enum_nodes)) == SOME(linearize_linearize_block(b, k)))
    ),
    seq([
      @tactics.gen_tac, @lists.list_induct_tac, rw([mem, body_cons]), gens,
      @tactics.thenl(@class.asm_cases_tac(tm("(pc : Positive) == h")), @list.List([
        seq([
          asm_rw([]), @tactics.disch_then(h => seq([
            @tactics.exists_tac(tm("linearize_linearize_body((f : Ltl_function), (t : List[Positive]))")),
            asm_rw([h, find, is_label]),
          ])),
        ]),
        seq([
          asm_rw([]),
          @tactics.disch_then(hmem => @tactics.disch_then(hcode => {
            @tactics.first_assum(ih => {
              let found = @drule.match_mp(@drule.match_mp(ih)(hmem))(hcode)
              @tactics.choose_then(h => seq([
                code_split, asm_rw([find, is_label, find_block]),
                @tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.rand(@kernel.concl(h))))),
                @tactics.accept_tac(h),
              ]))(found)
            })
          })),
        ]),
      ])),
    ]))
  let prefix = linearize_oracle_arg + "∀ f : Ltl_function, ∀ tf : Linear_function, ∀ pc : Positive, ∀ b : Ltl_bblock, "
  let hypotheses = "linearize_transf_function(enumerate_aux, f) == OK(tf) → ptree_get(pc, ltl_fn_code(f)) == SOME(b) → pmap_get(pc, linearize_reachable(f)) == T → "
  lemma("linearize_find_label_lin",
    prefix + hypotheses + "(∃ k : Linear_code, linear_find_label(pc, linear_fn_code(tf)) == SOME(linearize_linearize_block(b, k)))",
    seq([
      gens, @tactics.disch_then(hf => @tactics.choose_then(parts => {
        let (enum_ok, shape) = @bool.conj_pair(parts)
        let complete = @drule.match_mp(thm("linearize_enumerate_complete"))(enum_ok)
        let f = @kernel.rand(@equal.lhand(@kernel.concl(enum_ok)))
        let lookup = @bool.ispec(f, thm("linearize_find_label_lin_rec"))
        seq([
          rw([shape, thm("linear_fn_code"), find_add]),
          @tactics.disch_then(hcode => @tactics.disch_then(hreach => {
            let pc = @equal.lhand(@equal.lhand(@kernel.concl(hcode)))
            let b = @kernel.rand(@kernel.rand(@kernel.concl(hcode)))
            let ens = @kernel.rand(@kernel.rand(@kernel.concl(enum_ok)))
            let complete = @bool.ispecl(@list.List([pc, b]), complete)
            let lookup = @bool.ispecl(@list.List([ens, pc, b]), lookup)
            let reached = @bool.eqt_intro(hreach)
            let in_enum = @bool.mp(@bool.mp(complete, hcode), reached)
            @tactics.accept_tac(@bool.mp(@bool.mp(lookup, in_enum), hcode))
          })),
        ])
      })(@drule.match_mp(thm("linearize_transf_function_inv"))(hf))),
    ]))
  lemma("linearize_find_label_lin_inv",
    prefix + "∀ k : Linear_code, " + hypotheses +
    "linear_find_label(pc, linear_fn_code(tf)) == SOME(k) → (∃ k' : Linear_code, k == linearize_linearize_block(b, k'))",
    seq([
      gens, @tactics.disch_then(hf => @tactics.disch_then(hcode => @tactics.disch_then(hreach => {
        let found = @drule.match_mp(@drule.match_mp(@drule.match_mp(thm("linearize_find_label_lin"))(hf))(hcode))(hreach)
        @tactics.choose_then(h => {
          let k = @kernel.rand(@kernel.rand(@kernel.rand(@kernel.concl(h))))
          seq([rw([h] + opt), @tactics.disch_tac, @tactics.exists_tac(k), asm_rw([])])
        })(found)
      }))),
    ]))
  lemma("linearize_label_in_add_branch",
    "∀ lbl : Positive, ∀ s : Positive, ∀ k : Linear_code, MEM(Linear_Llabel(lbl), linearize_add_branch(s, k)) → MEM(Linear_Llabel(lbl), k)",
    seq([rw([add]), gens, @class.cond_cases_tac, rw([mem] + instr)]))
  let in_add = thm("linearize_label_in_add_branch")
  lemma("linearize_label_in_lin_block",
    "∀ lbl : Positive, ∀ k : Linear_code, ∀ b : Ltl_bblock, MEM(Linear_Llabel(lbl), linearize_linearize_block(b, k)) → MEM(Linear_Llabel(lbl), k)",
    seq([
      @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac, ltl_cases,
      asm_rw([block, mem] + instr),
      @tactics.try_tac(@class.cond_cases_tac), rw([mem] + instr),
      op_meson([in_add]),
    ]))
  let in_block = thm("linearize_label_in_lin_block")
  lemma("linearize_label_in_lin_rec",
    "∀ f : Ltl_function, ∀ lbl : Positive, ∀ enum_nodes : List[Positive], MEM(Linear_Llabel(lbl), linearize_linearize_body(f, enum_nodes)) → MEM(lbl, enum_nodes)",
    @tactics.thenl(seq([@tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac]), @list.List([
      rw([body, thm("list_fold_right_eq"), mem]),
      seq([rw([body_cons, mem]), code_split, asm_rw([mem] + instr), op_meson([in_block])]),
    ])))
  lemma("linearize_unique_labels_add_branch",
    "∀ lbl : Positive, ∀ k : Linear_code, linearize_unique_labels(k) → linearize_unique_labels(linearize_add_branch(lbl, k))",
    seq([rw([add]), gens, @class.cond_cases_tac, rw([labels])]))
  let unique_add = thm("linearize_unique_labels_add_branch")
  lemma("linearize_unique_labels_lin_block",
    "∀ k : Linear_code, ∀ b : Ltl_bblock, linearize_unique_labels(k) → linearize_unique_labels(linearize_linearize_block(b, k))",
    seq([
      @tactics.gen_tac, @lists.list_induct_tac, ltl_cases, asm_rw([block, labels]),
      @tactics.try_tac(@class.cond_cases_tac), rw([labels]), op_meson([unique_add]),
    ]))
  lemma("linearize_unique_labels_lin_rec",
    "∀ f : Ltl_function, ∀ enum_nodes : List[Positive], list_norepet(enum_nodes) → linearize_unique_labels(linearize_linearize_body(f, enum_nodes))",
    @tactics.thenl(seq([@tactics.gen_tac, @lists.list_induct_tac]), @list.List([
      rw([body, thm("list_fold_right_eq"), labels]),
      seq([
        rw([body_cons, thm("list_norepet_cons_iff")]), code_split, asm_rw([labels]),
        op_meson([in_block, thm("linearize_label_in_lin_rec"), thm("linearize_unique_labels_lin_block")]),
      ]),
    ])))
  lemma("linearize_unique_labels_transf_function",
    linearize_oracle_arg + "∀ f : Ltl_function, ∀ tf : Linear_function, linearize_transf_function(enumerate_aux, f) == OK(tf) → linearize_unique_labels(linear_fn_code(tf))",
    seq([
      gens, @tactics.disch_then(h => @tactics.choose_then(found => {
        let (enum_ok, shape) = @bool.conj_pair(found)
        let norepet = @drule.match_mp(thm("linearize_enumerate_norepet"))(enum_ok)
        let f = @kernel.rand(@equal.lhand(@kernel.concl(enum_ok)))
        let body = @drule.match_mp(@bool.ispec(f, thm("linearize_unique_labels_lin_rec")))(norepet)
        seq([rw([shape, thm("linear_fn_code")]), @tactics.match_accept_tac(@drule.match_mp(unique_add)(body))])
      })(@drule.match_mp(thm("linearize_transf_function_inv"))(h))),
    ]))
  lemma("linearize_is_tail_find_label",
    "∀ lbl : Positive, ∀ c2 : Linear_code, ∀ c1 : Linear_code, linear_find_label(lbl, c1) == SOME(c2) → is_tail(c2, c1)",
    seq([
      @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac, rw([find] + opt),
      @class.cond_cases_tac, rw(opt), op_meson(tails),
    ]))
  let peel = thm("is_tail_cons_left")
  lemma("linearize_is_tail_add_branch",
    "∀ lbl : Positive, ∀ c1 : Linear_code, ∀ c2 : Linear_code, is_tail(linearize_add_branch(lbl, c1), c2) → is_tail(c1, c2)",
    seq([rw([add]), gens, @class.cond_cases_tac, op_meson([peel])]))
  lemma("linearize_is_tail_lin_block",
    "∀ b : Ltl_bblock, ∀ c1 : Linear_code, ∀ c2 : Linear_code, is_tail(linearize_linearize_block(b, c1), c2) → is_tail(c1, c2)",
    seq([
      @lists.list_induct_tac, ltl_cases, rw([block]), gens,
      @tactics.try_tac(@class.cond_cases_tac), op_meson([peel, thm("linearize_is_tail_add_branch")]),
    ]))
}

///|
fn prove_linearize_branches() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = kildall_asm_rw
  let steps = @bool.conjuncts_rule(thm("linear_step_rules")).to_array()
  let e0 = thm("e0")
  let starts = thm("linearize_starts_with")
  let plus = "smallstep_plus(linear_step, genv_globalenv(tp)"
  let state = (code : String) => "Linear_State(s, f, sp, \{code}, ls, m)"
  let peel = thm("is_tail_cons_left")
  let plus_one = @simp.rewrite_rule(@list.List([e0]))(thm("smallstep_plus_one"))
  let plus_star = @simp.rewrite_rule(@list.List([e0]))(thm("smallstep_plus_star"))
  lemma("linearize_starts_with_correct",
    (
      $|∀ tp : Linear_program, ∀ lbl : Positive, ∀ c1 : Linear_code, ∀ c2 : Linear_code, ∀ c3 : Linear_code,
      $|∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val, ∀ ls : Locmap_t, ∀ m : Mem,
      $|is_tail(c1, c2) → linearize_unique_labels(c2) → linearize_starts_with(lbl, c1) == T →
      $|linear_find_label(lbl, c2) == SOME(c3) →
      $|\{plus}, \{state("c1")}, NIL, \{state("c3")})
    ),
    g => {
      let prefix = @tactics.prove(tm(
        "∀ ge : Linear_genv, ∀ u : Linear_state, ∀ v : Linear_state, ∀ w : Linear_state, linear_step(ge, u, NIL, v) && smallstep_star(linear_step, ge, v, NIL, w) → smallstep_plus(linear_step, ge, u, NIL, w)",
      ), seq([
        gens, @tactics.disch_then(h => {
          let (first, rest) = @bool.conj_pair(h)
          let step = @drule.match_mp(thm("smallstep_plus_left"))(first)
          let step = @drule.match_mp(step)(rest)
          let step = @simp.rewrite_rule(@list.List([thm("eapp"), @lists.thm("APPEND")]))(step)
          @tactics.accept_tac(@bool.mp(@bool.spec(tm("(NIL : List[Event])"), step), @kernel.refl(tm("(NIL : List[Event])"))))
        }),
      ]))
      let label_case = seq([
        rw([starts]), @tactics.disch_tac, @tactics.disch_tac,
        @tactics.thenl(@class.asm_cases_tac(tm("(lbl : Positive) == a")), @list.List([
          seq([
            asm_rw([]), @tactics.disch_tac,
            @tactics.thenl(@tactics.subgoal_then(tm("(t : Linear_code) == c3"), h => @tactics.assume_tac(h)), @list.List([
              op_meson([thm("linearize_find_label_unique")]), @tactics.all_tac,
            ])),
            asm_rw([]), @tactics.match_mp_tac(plus_one), @tactics.match_accept_tac(steps[8]),
          ]),
          seq([
            asm_rw([]), @tactics.disch_tac, @tactics.disch_tac,
            @tactics.match_mp_tac(prefix),
            @tactics.exists_tac(tm("Linear_State((s : List[Linear_stackframe]), (f : Linear_function), (sp : Val), (t : Linear_code), (ls : Locmap_t), (m : Mem))")),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              @tactics.match_accept_tac(steps[8]),
              seq([@tactics.match_mp_tac(plus_star), op_meson([peel])]),
            ])),
          ]),
        ])),
      ])
      let cases = Array::make(13, rw([starts]))
      cases[8] = label_case
      seq([
        @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac, rw([starts]),
        gens, @tactics.thenl(cases_on("h", "Linear_instruction", "linear_instruction"), @list.List(cases)),
      ])(g)
    })
  lemma("linearize_add_branch_correct",
    linearize_oracle_arg + (
      $|∀ tp : Linear_program, ∀ lbl : Positive, ∀ c : Linear_code, ∀ k : Linear_code,
      $|∀ s : List[Linear_stackframe], ∀ f : Ltl_function, ∀ tf : Linear_function, ∀ sp : Val, ∀ ls : Locmap_t, ∀ m : Mem,
      $|linearize_transf_function(enumerate_aux, f) == OK(tf) →
      $|is_tail(k, linear_fn_code(tf)) → linear_find_label(lbl, linear_fn_code(tf)) == SOME(c) →
      $|\{plus}, Linear_State(s, tf, sp, linearize_add_branch(lbl, k), ls, m), NIL, Linear_State(s, tf, sp, c, ls, m))
    ),
    seq([
      rw([thm("linearize_add_branch")]), gens,
      @tactics.disch_then(hf => {
        let unique = @drule.match_mp(thm("linearize_unique_labels_transf_function"))(hf)
        seq([
          @tactics.disch_tac, @tactics.disch_tac,
          @tactics.thenl(@class.cond_cases_tac, @list.List([
            op_meson([thm("linearize_starts_with_correct"), unique]),
            seq([@tactics.match_mp_tac(plus_one), @tactics.match_mp_tac(steps[9]), asm_rw([])]),
          ])),
        ])
      }),
    ]))
}

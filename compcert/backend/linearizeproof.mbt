// CompCert's backend/Linearizeproof.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. Section parameters and the enumeration oracle are explicit.
// The proof uses the shared pset and Kildall module laws. Commutation with
// linking is omitted, as for CleanupLabels. The enumeration and function
// inversions expose facts that Coq obtains with monadInv.

///|
let linearize_context : String = linearize_oracle_arg +
  "∀ p : Ltl_program, ∀ tp : Linear_program, linearize_match_prog(enumerate_aux, p, tp) → "

///|
fn define_linearize_proof() -> Unit raise {
  def("linearize_match_prog",
    (
      $|\{linearize_oracle_arg} ∀ p : Ltl_program, ∀ tp : Linear_program,
      $|linearize_match_prog(enumerate_aux, p, tp) == match_program(linker_fundef, linker_unit,
      $|  (ctx : Ltl_program) => (f : Ltl_fundef) => (tf : Linear_fundef) => linearize_transf_fundef(enumerate_aux, f) == OK(tf),
      $|  (x : Unit) => (y : Unit) => x == y, p, tp)
    ))
}

///|
fn prove_linearize_globalenvs() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = linearize_context
  let matched = thm("linearize_match_prog")
  let match_rules = [matched, thm("match_program")]
  let translate = (name : String) => seq([
    rw(match_rules), gens,
    @tactics.disch_then(h => @tactics.match_accept_tac(@drule.match_mp(thm(name))(h))),
  ])
  lemma("linearize_transf_program_match",
    linearize_oracle_arg + "∀ p : Ltl_program, ∀ tp : Linear_program, linearize_transf_program(enumerate_aux, p) == OK(tp) → linearize_match_prog(enumerate_aux, p, tp)",
    seq([rw([matched, thm("linearize_transf_program")]), @tactics.match_accept_tac(thm("match_transform_partial_program"))]))
  lemma("linearize_symbols_preserved",
    ctx + "(∀ id : Positive, genv_find_symbol(genv_globalenv(tp), id) == genv_find_symbol(genv_globalenv(p), id))",
    translate("genv_find_symbol_match"))
  lemma("linearize_senv_preserved",
    ctx + "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))",
    translate("genv_senv_match"))
  for (name, lookup, arg, ty) in [
    ("functions_translated", "genv_find_funct", "v", "Val"),
    ("function_ptr_translated", "genv_find_funct_ptr", "b", "Positive"),
  ] {
    lemma("linearize_" + name,
      ctx + "(∀ \{arg} : \{ty}, ∀ f : Ltl_fundef, \{lookup}(genv_globalenv(p), \{arg}) == SOME(f) → (∃ tf : Linear_fundef, \{lookup}(genv_globalenv(tp), \{arg}) == SOME(tf) && linearize_transf_fundef(enumerate_aux, f) == OK(tf)))",
      seq([
        rw(match_rules), gens,
        @tactics.disch_then(h => {
          let translated = @drule.match_mp(thm(lookup + "_match"))(h)
          seq([gens, @tactics.disch_then(hf =>
            @tactics.choose_then(@tactics.choose_then(facts => {
              let facts = @equal.conv_rule(@equal.depth_conv(@equal.beta_conv), facts)
              let parts = @bool.conjuncts_rule(facts).to_array()
              let tf = @kernel.rand(@kernel.rand(@kernel.concl(parts[0])))
              seq([@tactics.exists_tac(tf), @tactics.accept_tac(@bool.conj(parts[0], parts[1]))])
            }))(@drule.match_mp(translated)(hf)))])
        }),
      ]))
  }
  lemma("linearize_find_function_translated",
    ctx + "(∀ ros : Sum[Mreg, Positive], ∀ ls : Locmap_t, ∀ f : Ltl_fundef, ltl_find_function(genv_globalenv(p), ros, ls) == SOME(f) → (∃ tf : Linear_fundef, linear_find_function(genv_globalenv(tp), ros, ls) == SOME(tf) && linearize_transf_fundef(enumerate_aux, f) == OK(tf)))",
    seq([
      gens, @tactics.disch_then(h => {
        let get = (name : String) => @drule.match_mp(thm("linearize_" + name))(h)
        let rules = [thm("ltl_find_function"), thm("linear_find_function")]
        seq([
          gens, @tactics.thenl(cases_on("ros", "Sum[Mreg, Positive]", "sum"), @list.List([
            seq([rw(rules), @tactics.disch_then(hf =>
              @tactics.accept_tac(@drule.match_mp(get("functions_translated"))(hf)))]),
            seq([
              rw(rules + [get("symbols_preserved")]),
              kildall_split("genv_find_symbol(genv_globalenv((p : Ltl_program)), (a : Positive))", "option"),
              kildall_asm_rw([@ind_types.distinctness("option")]),
              @tactics.disch_then(hf => @tactics.accept_tac(@drule.match_mp(get("function_ptr_translated"))(hf))),
            ]),
          ])),
        ])
      }),
    ]))
}

///|
fn prove_linearize_reachability() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = kildall_asm_rw
  let reach = thm("linearize_reachable")
  let aux = thm("linearize_reachable_aux")
  let fallback = thm("pmap_gi")
  let ge = thm("lboolean_ge")

  let lattice = thm("lboolean_semilattice")
  let nodeset = @kernel.inst_type(
    @list.List([(@kernel.type_of(tm("(NIL : Ltl_bblock)")), @kernel.mk_vartype("I"))]),
    thm("kildall_nodeset_forward"),
  )
  let solver = (name : String) => {
    let rule = @drule.match_mp(thm("kildall_fixpoint_" + name))(lattice)
    let rule = @drule.match_mp(rule)(nodeset)
    let args = [
      tm("ltl_fn_code((f : Ltl_function))"), tm("ltl_successors_block"),
      tm("\{linearize_transfer}"), tm("ltl_fn_entrypoint((f : Ltl_function))"), tm("T"),
    ]
    @simp.rewrite_rule(@list.List([ge, thm("lboolean_eq")]))(
      @bool.ispecl(@list.List(args), rule),
    )
  }
  let split = kildall_split("linearize_reachable_aux((f : Ltl_function))", "option")
  lemma("linearize_reachable_entrypoint",
    "∀ f : Ltl_function, pmap_get(ltl_fn_entrypoint(f), linearize_reachable(f)) == T",
    seq([
      gens, rw([reach]), split, asm_rw([fallback]),
      @tactics.first_assum(h => {
        let solved = @simp.rewrite_rule(@list.List([aux]))(h)
        @tactics.accept_tac(@drule.match_mp(solver("entry"))(solved))
      }),
    ]))
  lemma("linearize_reachable_successors",
    "∀ f : Ltl_function, ∀ pc : Positive, ∀ pc' : Positive, ∀ b : Ltl_bblock, ptree_get(pc, ltl_fn_code(f)) == SOME(b) → MEM(pc', ltl_successors_block(b)) → pmap_get(pc, linearize_reachable(f)) == T → pmap_get(pc', linearize_reachable(f)) == T",
    seq([
      gens, rw([reach]), split, asm_rw([fallback]),
      @tactics.first_assum(h => {
        let solved = @simp.rewrite_rule(@list.List([aux]))(h)
        let applied = @drule.match_mp(solver("solution"))(solved)
        seq([
          @tactics.disch_then(hcode => @tactics.disch_then(hmem => {
            let order = @drule.match_mp(@drule.match_mp(applied)(hcode))(hmem)
            @tactics.mp_tac(order)
          })),
          op_meson([]),
        ])
      }),
    ]))
}

///|
fn prove_linearize_enumeration() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = kildall_asm_rw
  let map = linearize_reach_map
  let set = linearize_set
  let nodes = thm("linearize_nodeset_of_list")
  let pset_add = thm("pset_add_iff")
  let mem = @lists.thm("MEM")
  let result = tailcall_constructor_rules(["res"])
  let norepet = [thm("list_norepet_nil_iff"), thm("list_norepet_cons_iff")]
  lemma("linearize_nodeset_of_list_correct",
    (
      $|∀ l : List[Positive], ∀ s : \{set}, ∀ s' : \{set},
      $|linearize_nodeset_of_list(l, s) == OK(s') →
      $|list_norepet(l) &&
      $|  (∀ pc : Positive, pset_in(pc, s') == (pset_in(pc, s) || MEM(pc, l))) &&
      $|  (∀ pc : Positive, MEM(pc, l) → !pset_in(pc, s))
    ),
    @tactics.thenl(@lists.list_induct_tac, @list.List([
      seq([rw([nodes, mem] + norepet + result), gens, @tactics.disch_then(eq => @tactics.subst1_tac(eq)), rw([])]),
      seq([
        gens, rw([nodes]), @class.cond_cases_tac, asm_rw(result),
        @tactics.disch_then(h => @tactics.first_assum(ih => {
          let properties = @drule.match_mp(ih)(h)
          @tactics.mp_tac(properties)
        })),
        rw([pset_add, mem] + norepet),
        @tactics.disch_then(@tactics.strip_assume_tac),
        op_meson([@simp.rewrite_rule(@list.List([]))(thm("pset_not_mem_iff"))]),
      ]),
    ])))
  let scan = "fold_left((ok : Bool) => (kv : (Positive, Ltl_bblock)) => linearize_check_reachable_aux(reach, s, ok, FST(kv), SND(kv)), l, ok)"
  lemma("linearize_check_reachable_correct",
    (
      $|∀ f : Ltl_function, ∀ reach : \{map}, ∀ s : \{set}, ∀ pc : Positive, ∀ i : Ltl_bblock,
      $|linearize_check_reachable(f, reach, s) == T →
      $|ptree_get(pc, ltl_fn_code(f)) == SOME(i) → pmap_get(pc, reach) == T → pset_in(pc, s)
    ),
    g => {
      let valid = "((kv : (Positive, Ltl_bblock)) => pmap_get(FST(kv), reach) → pset_in(FST(kv), s))"
      let fold_correct = @tactics.prove(tm((
        $|∀ reach : \{map}, ∀ s : \{set}, ∀ l : List[(Positive, Ltl_bblock)], ∀ ok : Bool,
        $|\{scan} == (ok && ALL(\{valid}, l))
      )), seq([
        @tactics.gen_tac, @tactics.gen_tac,
        @tactics.thenl(@lists.list_induct_tac, @list.List([
          rw([thm("fold_left"), @lists.thm("ALL")]),
          seq([
            @tactics.gen_tac, asm_rw([thm("fold_left"), @lists.thm("ALL"), thm("linearize_check_reachable_aux")]),
            @class.cond_cases_tac, asm_rw([thm("pset_in")]), op_meson([]),
          ]),
        ])),
      ]))
      seq([
        rw([thm("linearize_check_reachable"), thm("ptree_fold_spec"), fold_correct,
          @equal.gsym(@lists.thm("ALL_MEM"))]), gens,
        @tactics.disch_then(visited => @tactics.disch_then(code => {
          let found = @drule.match_mp(thm("ptree_elements_correct"))(code)
          let kv = @equal.lhand(@kernel.concl(found))
          let checked = @bool.spec(kv, visited)
          let reachable = @bool.mp(checked, found)
          @tactics.match_accept_tac(@simp.rewrite_rule(@list.List([@pair.thm("FST")]))(reachable))
        })),
      ])(g)
    })
  lemma("linearize_enumerate_inv",
    linearize_oracle_arg + (
      $|∀ f : Ltl_function, ∀ enum_nodes : List[Positive], linearize_enumerate(enumerate_aux, f) == OK(enum_nodes) →
      $|  (∃ s : \{set}, linearize_nodeset_of_list(enum_nodes, pset_empty) == OK(s) &&
      $|    linearize_check_reachable(f, linearize_reachable(f), s))
    ),
    seq([
      gens, rw([thm("linearize_enumerate")]),
      @tactics.disch_then(h => @tactics.choose_then(step => {
        let (nodes_ok, checked) = @bool.conj_pair(step)
        let checked = @equal.conv_rule(@equal.depth_conv(@equal.beta_conv), checked)
        seq([
          @tactics.mp_tac(checked), @class.cond_cases_tac, rw(result),
          @tactics.disch_then(eq => {
            let nodes_ok = @simp.rewrite_rule(@list.List([eq]))(nodes_ok)
            seq([
              @tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.concl(nodes_ok)))),
              @tactics.assume_tac(nodes_ok), asm_rw([]),
            ])
          }),
        ])
      })(@drule.match_mp(thm("bind_inversion"))(h))),
    ]))
  let inv = thm("linearize_enumerate_inv")
  let wf_nodes = thm("linearize_nodeset_of_list_correct")
  lemma("linearize_enumerate_complete",
    linearize_oracle_arg + "∀ f : Ltl_function, ∀ enum_nodes : List[Positive], ∀ pc : Positive, ∀ i : Ltl_bblock, linearize_enumerate(enumerate_aux, f) == OK(enum_nodes) → ptree_get(pc, ltl_fn_code(f)) == SOME(i) → pmap_get(pc, linearize_reachable(f)) == T → MEM(pc, enum_nodes)",
    seq([
      gens, @tactics.disch_then(h => @tactics.choose_then(found => {
        let (built, checked) = @bool.conj_pair(found)
        let membership = @bool.conjunct1(@bool.conjunct2(@drule.match_mp(wf_nodes)(built)))
        let check = @drule.match_mp(thm("linearize_check_reachable_correct"))(@bool.eqt_intro(checked))
        @tactics.disch_then(hcode => @tactics.disch_then(hreach => {
          let included = @drule.match_mp(@drule.match_mp(check)(hcode))(hreach)
          @tactics.accept_tac(@simp.rewrite_rule(@list.List([membership, thm("pset_empty_1")]))(included))
        }))
      })(@drule.match_mp(inv)(h))),
    ]))
  lemma("linearize_enumerate_norepet",
    linearize_oracle_arg + "∀ f : Ltl_function, ∀ enum_nodes : List[Positive], linearize_enumerate(enumerate_aux, f) == OK(enum_nodes) → list_norepet(enum_nodes)",
    seq([
      gens, @tactics.disch_then(h => @tactics.choose_then(found =>
        @tactics.accept_tac(@bool.conjunct1(@drule.match_mp(wf_nodes)(@bool.conjunct1(found)))),
      )(@drule.match_mp(inv)(h))),
    ]))
}

///|
fn prove_linearize_function() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let oracle = linearize_oracle_arg
  let transf = "linearize_transf_function(enumerate_aux, f) == OK(tf)"
  let fields = [
    thm("linear_fn_code"), thm("linear_fn_sig"), thm("linear_fn_stacksize"),
  ]
  let fun_inv = "linearize_transf_function_inv"
  lemma(fun_inv,
    oracle + (
      $|∀ f : Ltl_function, ∀ tf : Linear_function, \{transf} →
      $|(∃ enum_nodes : List[Positive], linearize_enumerate(enumerate_aux, f) == OK(enum_nodes) &&
      $|  tf == Linear_Mkfunction(ltl_fn_sig(f), ltl_fn_stacksize(f),
      $|    linearize_add_branch(ltl_fn_entrypoint(f), linearize_linearize_body(f, enum_nodes))))
    ),
    seq([
      rw([thm("linearize_transf_function")]), gens,
      @tactics.disch_then(h => @tactics.choose_then(found => {
        let (enum_ok, eq) = @bool.conj_pair(found)
        seq([
          @tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.concl(enum_ok)))),
          @tactics.accept_tac(@bool.conj(enum_ok,
            @equal.sym(@simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(eq)),
          )),
        ])
      })(@drule.match_mp(thm("bind_inversion"))(h))),
    ]))
  lemma("linearize_stacksize_preserved",
    oracle + "∀ f : Ltl_function, ∀ tf : Linear_function, \{transf} → linear_fn_stacksize(tf) == ltl_fn_stacksize(f)",
    seq([
      gens, @tactics.disch_then(h => @tactics.choose_then(found =>
        rw([@bool.conjunct2(found)] + fields),
      )(@drule.match_mp(thm(fun_inv))(h))),
    ]))
  lemma("linearize_sig_preserved",
    oracle + "∀ f : Ltl_fundef, ∀ tf : Linear_fundef, linearize_transf_fundef(enumerate_aux, f) == OK(tf) → linear_funsig(tf) == ltl_funsig(f)",
    seq([
      gens, @tactics.thenl(cases_on("f", "Ltl_fundef", "fundef"), @list.List([
        seq([
          rw([thm("linearize_transf_fundef"), thm("transf_partial_fundef"), thm("ltl_funsig")]),
          @tactics.disch_then(h => @tactics.choose_then(found => {
            let (transformed, eq) = @bool.conj_pair(found)
            let result = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(eq)
            @tactics.choose_then(shape => rw([@equal.sym(result), @bool.conjunct2(shape), thm("linear_funsig")] + fields))(
              @drule.match_mp(thm(fun_inv))(transformed),
            )
          })(@drule.match_mp(thm("bind_inversion"))(h))),
        ]),
        seq([
          rw([thm("linearize_transf_fundef"), thm("transf_partial_fundef"), @ind_types.injectivity("res")]),
          @tactics.disch_then(h => rw([@equal.sym(h), thm("linear_funsig"), thm("ltl_funsig")])),
        ]),
      ])),
    ]))
}

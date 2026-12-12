// CompCert's backend/Tunneling.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. U is the PTree instance of UnionFind. HOL equality replaces
// peq, and wfiter_iterate implements record_conds with Coq's measure.
// tunneling_record_conds_step is the step function for that recursion.

///|
let tunneling_uf = "Unionfind_ptree"

///|
let tunneling_cu = "(Ltl_code, \{tunneling_uf})"

///|
let tunneling_cuc = "(\{tunneling_cu}, Bool)"

///|
fn define_tunneling() -> Unit raise {
  let uf = tunneling_uf
  let cu = tunneling_cu
  let cuc = tunneling_cuc
  def("tunneling_record_branch",
    (
      $|∀ u : \{uf}, ∀ pc : Positive, ∀ b : Ltl_bblock,
      $| tunneling_record_branch(u, pc, b) == (match b {
      $|   NIL => u;
      $|   CONS(i, rest) => match i {
      $|     Lbranch(s) => unionfind_ptree_union(u, pc, s); other => u
      $|   }
      $| })
    ))
  def("tunneling_record_branches",
    "∀ f : Ltl_function, tunneling_record_branches(f) == ptree_fold(tunneling_record_branch, ltl_fn_code(f), unionfind_ptree_empty)")
  def("tunneling_record_cond",
    (
      $|∀ st : \{cuc}, ∀ pc : Positive, ∀ b : Ltl_bblock,
      $| tunneling_record_cond(st, pc, b) == (match b {
      $|   NIL => st;
      $|   CONS(i, rest) => match i {
      $|     Lcond(cond, args, s1, s2) =>
      $|       if unionfind_ptree_repr(SND(FST(st)), s1) == unionfind_ptree_repr(SND(FST(st)), s2) {
      $|         ((ptree_remove(pc, FST(FST(st))), unionfind_ptree_union(SND(FST(st)), pc, s1)), T)
      $|       } else { st };
      $|     other => st
      $|   }
      $| })
    ))
  def("tunneling_record_conds_1",
    "∀ cu : \{cu}, tunneling_record_conds_1(cu) == ptree_fold(tunneling_record_cond, FST(cu), (cu, F))")
  def("tunneling_measure_state",
    "∀ cu : \{cu}, tunneling_measure_state(cu) == LENGTH(ptree_elements(FST(cu)))")
  def("tunneling_record_conds_step",
    (
      $|∀ cu : \{cu}, tunneling_record_conds_step(cu) ==
      $| LET((st : \{cuc}) => if SND(st) { INR(FST(st)) } else { INL(SND(cu)) }, tunneling_record_conds_1(cu))
    ))
  def("tunneling_record_conds",
    "∀ cu : \{cu}, tunneling_record_conds(cu) == wfiter_iterate(tunneling_record_conds_step, cu)")
  def("tunneling_record_gotos",
    "∀ f : Ltl_function, tunneling_record_gotos(f) == tunneling_record_conds((ltl_fn_code(f), tunneling_record_branches(f)))")
  def("tunneling_tunnel_instr",
    (
      $|∀ u : \{uf}, ∀ i : Ltl_instruction,
      $| tunneling_tunnel_instr(u, i) == (match i {
      $|   Lbranch(s) => Lbranch(unionfind_ptree_repr(u, s));
      $|   Lcond(cond, args, s1, s2) =>
      $|     if unionfind_ptree_repr(u, s1) == unionfind_ptree_repr(u, s2) {
      $|       Lbranch(unionfind_ptree_repr(u, s1))
      $|     } else { Lcond(cond, args, unionfind_ptree_repr(u, s1), unionfind_ptree_repr(u, s2)) };
      $|   Ljumptable(arg, tbl) => Ljumptable(arg, MAP(unionfind_ptree_repr(u), tbl));
      $|   other => i
      $| })
    ))
  def("tunneling_tunnel_block",
    "∀ u : \{uf}, ∀ b : Ltl_bblock, tunneling_tunnel_block(u, b) == MAP(tunneling_tunnel_instr(u), b)")
  def("tunneling_tunnel_function",
    (
      $|∀ f : Ltl_function, tunneling_tunnel_function(f) ==
      $| Ltl_Mkfunction(ltl_fn_sig(f), ltl_fn_stacksize(f),
      $|   ptree_map1(tunneling_tunnel_block(tunneling_record_gotos(f)), ltl_fn_code(f)),
      $|   unionfind_ptree_repr(tunneling_record_gotos(f), ltl_fn_entrypoint(f)))
    ))
  def("tunneling_tunnel_fundef",
    "∀ f : Ltl_fundef, tunneling_tunnel_fundef(f) == transf_fundef(tunneling_tunnel_function, f)")
  def("tunneling_tunnel_program",
    "∀ p : Ltl_program, tunneling_tunnel_program(p) == transform_program(tunneling_tunnel_fundef, p)")
}

///|
fn prove_tunneling_record_conds() -> Unit raise {
  let cu = tunneling_cu
  let cuc = tunneling_cuc
  let tm = @common.tm
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = kildall_asm_rw
  let fst = @pair.thm("FST")
  let snd = @pair.thm("SND")
  def("tunneling_record_conds_invariant",
    (
      $|∀ c0 : Ltl_code, ∀ st : \{cuc},
      $| tunneling_record_conds_invariant(c0, st) ==
      $|  (if SND(st) { LENGTH(ptree_elements(FST(FST(st)))) < LENGTH(ptree_elements(c0)) }
      $|   else { FST(FST(st)) == c0 })
    ))
  let invariant = thm("tunneling_record_conds_invariant")
  lemma("tunneling_record_cond_decreases",
    (
      $|∀ c0 : Ltl_code, ∀ st : \{cuc}, ∀ pc : Positive, ∀ b : Ltl_bblock,
      $| tunneling_record_conds_invariant(c0, st) → ptree_get(pc, c0) == SOME(b) →
      $| tunneling_record_conds_invariant(c0, tunneling_record_cond(st, pc, b))
    ),
    seq([
      gen, @tactics.disch_then(inv => @tactics.disch_then(lookup => {
        let st = "(st : \{cuc})"
        let c0 = "(c0 : Ltl_code)"
        let pc = "(pc : Positive)"
        let cut = @bool.ispecl(@list.List([tm(pc), tm("FST(FST(\{st}))")]), thm("tunneling_cardinal_remove_le"))
        let lex = @int.arith_rule(tm("∀ x : Num, ∀ y : Num, ∀ z : Num, x <= y → y < z → x < z"))
        seq([
          @tactics.assume_tac(lookup),
          @tactics.thenl(@tactics.struct_cases_then(eq => @tactics.subst_all_tac(eq))(
            @bool.ispec(tm("(b : Ltl_bblock)"), @ind_types.cases("list"))), @list.List([
            @tactics.all_tac,
            @tactics.first_assum(h => {
              let (_, some) = @kernel.dest_eq(@kernel.concl(h))
              guard tailcall_head("SOME", some) else { raise Failure("expected a present block") }
              let block = @kernel.rand(some)
              guard tailcall_head("CONS", block) else { raise Failure("expected a nonempty block") }
              let head = @basics.strip_comb(block).1.to_array()[0]
              @tactics.struct_cases_then(eq => @tactics.subst_all_tac(eq))(
                @bool.ispec(head, @ind_types.cases("ltl_instruction")))
            }),
          ])),
          rw([thm("tunneling_record_cond"), inv]),
          @tactics.try_tac(@class.cond_cases_tac),
          rw([invariant, fst, snd, inv]),
          @tactics.thenl(@class.asm_cases_tac(tm("SND(\{st})")), @list.List([
            seq([
              @tactics.first_x_assum(flag => {
                let strict = @simp.rewrite_rule(@list.List([invariant, flag]))(inv)
                @tactics.accept_tac(@bool.mp(@bool.mp(@bool.ispecl(@list.List([
                  tm("LENGTH(ptree_elements(ptree_remove(\{pc}, FST(FST(\{st})))))"),
                  tm("LENGTH(ptree_elements(FST(FST(\{st}))))"),
                  tm("LENGTH(ptree_elements(\{c0}))"),
                ]), lex), cut), strict))
              }),
            ]),
            @tactics.first_x_assum(flag => {
              let unchanged = @simp.rewrite_rule(@list.List([invariant, flag]))(inv)
              @tactics.first_assum(link => {
                let decreased = @drule.match_mp(thm("tunneling_cardinal_remove"))(link)
                rw([unchanged, decreased])
              })
            }),
          ])),
        ])
      })),
    ]))
  let fold = "fold_left((st : \{cuc}) => (kv : (Positive, Ltl_bblock)) => tunneling_record_cond(st, FST(kv), SND(kv)), l, st)"
  lemma("tunneling_record_conds_fold",
    (
      $|∀ c0 : Ltl_code, ∀ l : List[(Positive, Ltl_bblock)],
      $| (∀ pc : Positive, ∀ b : Ltl_bblock, MEM((pc, b), l) → ptree_get(pc, c0) == SOME(b)) →
      $| (∀ st : \{cuc}, tunneling_record_conds_invariant(c0, st) → tunneling_record_conds_invariant(c0, \{fold}))
    ),
    seq([
      @tactics.gen_tac,
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        rw([thm("fold_left")]),
        seq([
          rw([thm("fold_left")]),
          @tactics.disch_then(valid => seq([
            @tactics.gen_tac, @tactics.disch_then(inv => {
              let h = "(h : (Positive, Ltl_bblock))"
              let c0 = "(c0 : Ltl_code)"
              let st = "(st : \{cuc})"
              let next = tm("tunneling_record_cond(\{st}, FST(\{h}), SND(\{h}))")
              @tactics.first_assum(ih => {
                let step = @bool.ispecl(@list.List([tm(c0), tm(st), tm("FST(\{h})"), tm("SND(\{h})")]),
                  thm("tunneling_record_cond_decreases"))
                let present = @simp.rewrite_rule(@list.List([@pair.thm("PAIR"), @lists.thm("MEM")]))(
                  @bool.ispecl(@list.List([tm("FST(\{h})"), tm("SND(\{h})")]), valid))
                seq([
                  @tactics.subgoal_then(tm("∀ pc : Positive, ∀ b : Ltl_bblock, MEM((pc, b), (t : List[(Positive, Ltl_bblock)])) → ptree_get(pc, \{c0}) == SOME(b)"),
                    tail => @tactics.accept_tac(@bool.mp(
                      @bool.spec(next, @bool.mp(ih, tail)), @bool.mp(@bool.mp(step, inv), present)))),
                  @meson.asm_meson_tac(@list.List([
                    @simp.rewrite_rule(@list.List([@lists.thm("MEM")]))(valid),
                  ])),
                ])
              })
            }),
          ])),
        ]),
      ])),
    ]))
  lemma("tunneling_record_conds_1_decreases",
    (
      $|∀ cu : \{cu}, SND(tunneling_record_conds_1(cu)) →
      $| tunneling_measure_state(FST(tunneling_record_conds_1(cu))) < tunneling_measure_state(cu)
    ),
    seq([
      gen, @tactics.disch_tac,
      @tactics.thenl(@tactics.subgoal_then(tm(
        "tunneling_record_conds_invariant(FST((cu : \{cu})), tunneling_record_conds_1(cu))"
      ), fact => seq([
        @tactics.mp_tac(fact), asm_rw([invariant, thm("tunneling_measure_state")]),
      ])), @list.List([
        goal => {
          let c = tm("FST((cu : \{cu}))")
          let l = tm("ptree_elements(FST((cu : \{cu})))")
          let rule = @bool.ispecl(@list.List([c, l]), thm("tunneling_record_conds_fold"))
          let present = @bool.ispec(c, thm("ptree_elements_complete"))
          let apply = @bool.spec(tm("((cu : \{cu}), F)"), @bool.mp(rule, present))
          seq([
            @tactics.mp_tac(apply),
            rw([thm("tunneling_record_conds_1"), thm("ptree_fold_spec"), invariant, fst, snd]),
          ])(goal)
        },
      ])),
    ]))
  let order = tm("MEASURE(tunneling_measure_state)")
  let iterate = @bool.ispecl(@list.List([tm("tunneling_record_conds_step"), order]), thm("wfiter_unroll_iterate"))
  lemma("tunneling_record_conds_unroll",
    (
      $|∀ cu : \{cu}, tunneling_record_conds(cu) ==
      $| (if SND(tunneling_record_conds_1(cu)) { tunneling_record_conds(FST(tunneling_record_conds_1(cu))) }
      $|  else { SND(cu) })
    ),
    seq([
      @tactics.mp_tac(iterate), rw([@wf.thm("WF_MEASURE")]),
      @tactics.thenl(@tactics.ants_tac, @list.List([
        seq([
          rw([thm("tunneling_record_conds_step"), @pair.thm("LET_DEF"), @wf.thm("MEASURE")]),
          gen, @class.cond_cases_tac,
          asm_rw([@ind_types.injectivity("sum"), @ind_types.distinctness("sum")]),
          @tactics.disch_tac, subst_vars(),
          @tactics.match_mp_tac(thm("tunneling_record_conds_1_decreases")), asm_rw([]),
        ]),
        @tactics.disch_then(unroll => seq([
          gen, rw([thm("tunneling_record_conds")]),
          @tactics.conv_tac(@equal.land_conv(@simp.once_rewrite_conv(@list.List([unroll])))),
          rw([thm("tunneling_record_conds_step"), @pair.thm("LET_DEF")]),
          @class.cond_cases_tac, asm_rw([]),
        ])),
      ])),
    ]))
}

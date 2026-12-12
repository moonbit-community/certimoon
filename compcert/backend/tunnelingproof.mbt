// CompCert's backend/Tunnelingproof.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. The program and function section parameters are explicit.
// Coq's dependent witnesses are HOL existential witnesses.

///|
let tunneling_context =
  "∀ p : Ltl_program, ∀ tp : Ltl_program, tunneling_match_prog(p, tp) → "

///|
fn define_tunneling_proof() -> Unit raise {
  def("tunneling_match_prog",
    (
      $|∀ p : Ltl_program, ∀ tp : Ltl_program,
      $| tunneling_match_prog(p, tp) == match_program(linker_fundef, linker_unit,
      $|   (ctx : Ltl_program) => (f : Ltl_fundef) => (tf : Ltl_fundef) => tf == tunneling_tunnel_fundef(f),
      $|   (x : Unit) => (y : Unit) => x == y, p, tp)
    ))
  let uf = tunneling_uf
  let repr = (x : String) => "unionfind_ptree_repr(u, \{x})"
  for (kind, params, other, distance) in [
    ("branch", "∀ s : Positive, ", "s", "f(s)"),
    ("cond", "∀ s1 : Positive, ∀ s2 : Positive, ", "s1", "(if f(s1) <= f(s2) { f(s2) } else { f(s1) })"),
  ] {
    let ss = if kind == "branch" { "s" } else { "s1, s2" }
    def("tunneling_measure_" + kind,
      (
        $|∀ u : \{uf}, ∀ pc : Positive, \{params}∀ f : (Positive) -> Num, ∀ x : Positive,
        $| tunneling_measure_\{kind}(u, pc, \{ss}, f, x) ==
        $|  (if \{repr(other)} == pc { f(x) } else {
        $|    if \{repr("x")} == pc { f(x) + \{distance} + 1 } else { f(x) }
        $|  })
      ))
  }
  let branch = "\{repr("pc")} == pc || (\{repr("pc")} == \{repr("s")} && f(s) < f(pc))"
  def("tunneling_branch_map_correct_1",
    (
      $|∀ c : Ltl_code, ∀ u : \{uf}, ∀ f : (Positive) -> Num,
      $| tunneling_branch_map_correct_1(c, u, f) ==
      $|  (∀ pc : Positive, match ptree_get(pc, c) {
      $|    SOME(CONS(Lbranch(s), b)) => \{branch};
      $|    other => \{repr("pc")} == pc
      $|  })
    ))
  let conditional = "\{repr("pc")} == \{repr("s1")} && \{repr("pc")} == \{repr("s2")} && f(s1) < f(pc) && f(s2) < f(pc)"
  for (suffix, args, c, prem) in [
    ("_2", "∀ c : Ltl_code, ", "c, ", "ptree_get(pc, c) == NONE && "),
    ("", "", "", ""),
  ] {
    def("tunneling_branch_map_correct" + suffix,
      (
        $|∀ func : Ltl_function, \{args}∀ u : \{uf}, ∀ f : (Positive) -> Num,
        $| tunneling_branch_map_correct\{suffix}(func, \{c}u, f) ==
        $|  (∀ pc : Positive, match ptree_get(pc, ltl_fn_code(func)) {
        $|    SOME(CONS(Lbranch(s), b)) => \{branch};
        $|    SOME(CONS(Lcond(cond, args, s1, s2), b)) =>
        $|      \{repr("pc")} == pc || (\{prem}\{conditional});
        $|    other => \{repr("pc")} == pc
        $|  })
      ))
  }
  def("tunneling_code_compat",
    "∀ func : Ltl_function, ∀ c : Ltl_code, tunneling_code_compat(func, c) == (∀ pc : Positive, ∀ b : Ltl_bblock, ptree_get(pc, c) == SOME(b) → ptree_get(pc, ltl_fn_code(func)) == SOME(b))")
  def("tunneling_code_invariant",
    "∀ c0 : Ltl_code, ∀ c1 : Ltl_code, ∀ c2 : Ltl_code, tunneling_code_invariant(c0, c1, c2) == (∀ pc : Positive, ptree_get(pc, c0) == NONE → ptree_get(pc, c1) == ptree_get(pc, c2))")
  def("tunneling_branch_target",
    "∀ func : Ltl_function, ∀ pc : Positive, tunneling_branch_target(func, pc) == unionfind_ptree_repr(tunneling_record_gotos(func), pc)")
  def("tunneling_count_gotos",
    "∀ func : Ltl_function, tunneling_count_gotos(func) == select((f : (Positive) -> Num) => tunneling_branch_map_correct(func, tunneling_record_gotos(func), f))")
}

///|
fn prove_tunneling_globalenvs() -> Unit raise {
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let translate = (name : String) => seq([
    rw([thm("tunneling_match_prog")]), gen,
    @tactics.disch_then(h => @tactics.accept_tac(@drule.match_mp(thm(name))(h))),
  ])
  lemma("tunneling_transf_program_match",
    "∀ p : Ltl_program, tunneling_match_prog(p, tunneling_tunnel_program(p))",
    rw([thm("tunneling_match_prog"), thm("tunneling_tunnel_program"), thm("match_transform_program")]))
  lemma("tunneling_symbols_preserved",
    tunneling_context + "(∀ id : Positive, genv_find_symbol(genv_globalenv(tp), id) == genv_find_symbol(genv_globalenv(p), id))",
    translate("genv_find_symbol_transf"))
  lemma("tunneling_senv_preserved",
    tunneling_context + "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))",
    translate("genv_senv_transf"))
  for (name, lookup, arg, ty) in [
    ("functions_translated", "genv_find_funct", "v", "Val"),
    ("function_ptr_translated", "genv_find_funct_ptr", "b", "Positive"),
  ] {
    lemma("tunneling_" + name,
      tunneling_context + "(∀ \{arg} : \{ty}, ∀ f : Ltl_fundef, \{lookup}(genv_globalenv(p), \{arg}) == SOME(f) → \{lookup}(genv_globalenv(tp), \{arg}) == SOME(tunneling_tunnel_fundef(f)))",
      translate(lookup + "_transf"))
  }
  lemma("tunneling_sig_preserved",
    "∀ f : Ltl_fundef, ltl_funsig(tunneling_tunnel_fundef(f)) == ltl_funsig(f)",
    seq([gen, cases_on("f", "Ltl_fundef", "fundef"),
      rw([thm("tunneling_tunnel_fundef"), thm("transf_fundef"), thm("ltl_funsig"),
        thm("tunneling_tunnel_function"), thm("ltl_fn_sig")])]))
}

///|
fn prove_tunneling_measure_update() -> Unit raise {
  let repr = (x : String) => "unionfind_ptree_repr((u : Unionfind_ptree), (\{x} : Positive))"
  let changed = (x : String) => "unionfind_ptree_repr(unionfind_ptree_union(u, pc, s), (\{x} : Positive))"
  let union = thm("unionfind_ptree_repr_union_cases")
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = kildall_asm_rw
  let num_arith : @tactics.Tactic = goal =>
    @tactics.accept_tac(@int.arith_rule(goal.1))(goal)
  lemma("tunneling_union_preserves_canonical",
    (
      $|∀ u : Unionfind_ptree, ∀ pc : Positive, ∀ s : Positive, ∀ p : Positive,
      $| \{repr("pc")} == pc → \{repr("p")} == p → !(p == pc) → \{changed("p")} == p
    ),
    seq([rw([union]), gen, @tactics.repeat_tac(@tactics.disch_tac), asm_rw([])]))
  lemma("tunneling_union_preserves_class",
    (
      $|∀ u : Unionfind_ptree, ∀ pc : Positive, ∀ s : Positive, ∀ x : Positive, ∀ y : Positive,
      $| \{repr("x")} == \{repr("y")} → \{changed("x")} == \{changed("y")}
    ),
    seq([rw([union]), gen, @tactics.disch_tac, asm_rw([])]))
  lemma("tunneling_union_repr_target",
    (
      $|∀ u : Unionfind_ptree, ∀ pc : Positive, ∀ s : Positive,
      $| \{changed("pc")} == \{repr("s")} && \{changed("s")} == \{repr("s")}
    ),
    seq([rw([union]), gen, @class.cond_cases_tac, asm_rw([])]))
  let measure = thm("tunneling_measure_branch")
  let args = "∀ u : Unionfind_ptree, ∀ pc : Positive, ∀ s : Positive, ∀ f : (Positive) -> Num, "
  lemma("tunneling_measure_branch_less_preserved",
    args + "∀ x : Positive, ∀ y : Positive, \{repr("x")} == \{repr("y")} → f(x) < f(y) → tunneling_measure_branch(u, pc, s, f, x) < tunneling_measure_branch(u, pc, s, f, y)",
    seq([
      gen, @tactics.disch_then(same_class => seq([
        rw([measure, same_class]),
        @tactics.try_tac(@class.cond_cases_tac),
        @tactics.try_tac(@class.cond_cases_tac),
        num_arith,
      ])),
    ]))
  lemma("tunneling_measure_branch_successors",
    args + (
      $|\{repr("pc")} == pc → !(\{repr("s")} == pc) →
      $| tunneling_measure_branch(u, pc, s, f, s) < tunneling_measure_branch(u, pc, s, f, pc)
    ),
    seq([
      gen, @tactics.disch_then(root => @tactics.disch_then(other => seq([
        rw([measure, root, other]), num_arith,
      ]))),
    ]))
}

///|
fn tunneling_cases_block(block : @kernel.Term) -> @tactics.Tactic raise {
  let cases = @bool.ispec(block, @ind_types.cases("list"))
  @tactics.struct_cases_then(eq => {
    let (_, rhs) = @kernel.dest_eq(@kernel.concl(eq))
    let substitute = @tactics.subst_all_tac(eq)
    if tailcall_head("CONS", rhs) {
      let head = @basics.strip_comb(rhs).1.to_array()[0]
      seq([substitute, @tactics.struct_cases_then(h => @tactics.subst_all_tac(h))(
        @bool.ispec(head, @ind_types.cases("ltl_instruction")))])
    } else {
      substitute
    }
  })(cases)
}

///|
fn tunneling_cases_code(lookup : @kernel.Term) -> @tactics.Tactic raise {
  @tactics.struct_cases_then(eq => {
    let (_, rhs) = @kernel.dest_eq(@kernel.concl(eq))
    if tailcall_head("SOME", rhs) {
      seq([@tactics.assume_tac(eq), tunneling_cases_block(@kernel.rand(rhs))])
    } else {
      @tactics.assume_tac(eq)
    }
  })(@bool.ispec(lookup, @ind_types.cases("option")))
}

///|
fn prove_tunneling_record_branch() -> Unit raise {
  let tm = @common.tm
  let asm_rw = kildall_asm_rw
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let repr = (x : String) => "unionfind_ptree_repr((u : Unionfind_ptree), (\{x} : Positive))"
  let bmc = thm("tunneling_branch_map_correct_1")
  let rb = thm("tunneling_record_branch")
  let grs = thm("ptree_grs")
  let gro = thm("ptree_gro")
  let c = "(c : Ltl_code)"
  let u = "(u : Unionfind_ptree)"
  let pc = "(pc : Positive)"
  let p = "(p : Positive)"
  let f = "(f : (Positive) -> Num)"
  let get = tm("ptree_get(\{p}, \{c})")
  let split_pc = @class.asm_cases_tac(tm("(\{p} == \{pc})"))
  lemma("tunneling_branch_map_add_block",
    (
      $|∀ c : Ltl_code, ∀ u : Unionfind_ptree, ∀ f : (Positive) -> Num, ∀ pc : Positive,
      $| tunneling_branch_map_correct_1(ptree_remove(pc, c), u, f) →
      $| tunneling_branch_map_correct_1(c, u, f)
    ),
    seq([
      rw([bmc]), @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
      @tactics.disch_then(bmc_removed => seq([
        @tactics.x_gen_tac(tm(p)),
        @tactics.mp_tac(@bool.spec(tm(p), bmc_removed)),
        @tactics.thenl(split_pc, @list.List([
          seq([subst_vars(), rw([grs]), @tactics.disch_tac,
            tunneling_cases_code(tm("ptree_get(\{pc}, \{c})")), asm_rw([])]),
          seq([@simp.asm_simp_tac(@list.List([gro]))]),
        ])),
      ])),
    ]))
  lemma("tunneling_record_branch_at_root",
    (
      $|∀ c : Ltl_code, ∀ u : Unionfind_ptree, ∀ f : (Positive) -> Num,
      $|∀ pc : Positive, ∀ s : Positive, ∀ b : Ltl_bblock,
      $| tunneling_branch_map_correct_1(c, u, f) → ptree_get(pc, c) == SOME(CONS(Lbranch(s), b)) →
      $| \{repr("pc")} == pc →
      $| tunneling_branch_map_correct_1(c, unionfind_ptree_union(u, pc, s), tunneling_measure_branch(u, pc, s, f))
    ),
    seq([
      gen, @tactics.disch_then(old => seq([
        @tactics.disch_tac, @tactics.disch_tac, rw([bmc]), @tactics.x_gen_tac(tm(p)),
        @tactics.thenl(split_pc, @list.List([
          seq([
            subst_vars(), asm_rw([thm("tunneling_union_repr_target")]),
            @tactics.try_tac(@class.asm_cases_tac(tm("\{repr("s")} == pc"))),
            @simp.asm_simp_tac(@list.List([
              thm("tunneling_union_repr_target"), thm("tunneling_measure_branch_successors"),
            ])),
          ]),
          seq([
            @tactics.mp_tac(@bool.spec(tm(p), @simp.rewrite_rule(@list.List([bmc]))(old))),
            tunneling_cases_code(get),
            asm_rw([]), strip,
            @simp.asm_simp_tac(@list.List([
              thm("tunneling_union_preserves_canonical"), thm("tunneling_union_preserves_class"),
              thm("tunneling_measure_branch_less_preserved"), @theorems.thm("EQ_SYM_EQ"),
            ])),
            asm_rw([thm("unionfind_ptree_repr_union_cases")]),
            @tactics.repeat_tac(@class.cond_cases_tac), asm_rw([]),
          ]),
        ])),
      ])),
    ]))
  lemma("tunneling_record_branch_correct",
    (
      $|∀ c : Ltl_code, ∀ u : Unionfind_ptree, ∀ f : (Positive) -> Num,
      $|∀ pc : Positive, ∀ b : Ltl_bblock,
      $| tunneling_branch_map_correct_1(ptree_remove(pc, c), u, f) → ptree_get(pc, c) == SOME(b) →
      $| (∃ f' : (Positive) -> Num, tunneling_branch_map_correct_1(c, tunneling_record_branch(u, pc, b), f'))
    ),
    seq([
      gen, @tactics.disch_then(old => seq([
        @tactics.assume_tac(@drule.match_mp(thm("tunneling_branch_map_add_block"))(old)),
        @tactics.assume_tac(@simp.rewrite_rule(@list.List([grs]))(
          @bool.spec(tm(pc), @simp.rewrite_rule(@list.List([bmc]))(old)))),
        @tactics.disch_tac, tunneling_cases_block(tm("(b : Ltl_bblock)")), rw([rb]),
        @tactics.first(@list.List([
          seq([@tactics.exists_tac(tm(f)), @simp.asm_rewrite_tac(@list.List([])), @tactics.no_tac]),
          goal => {
            let (_, body) = @basics.dest_exists(goal.1)
            let update = @basics.strip_comb(body).1.to_array()[1]
            guard tailcall_head("unionfind_ptree_union", update) else { raise Failure("expected a union") }
            let dest = @kernel.rand(update)
            let value = linearize_mk("tunneling_measure_branch", [tm(u), tm(pc), dest, tm(f)])
            @tactics.first_assum(link => {
              let (_, some) = @kernel.dest_eq(@kernel.concl(link))
              guard tailcall_head("SOME", some) else { raise Failure("expected a lookup") }
              let (_, values) = @basics.strip_comb(@kernel.rand(some))
              let arguments = values.to_array()
              guard arguments.length() == 2 else { raise Failure("expected a branch and a tail") }
              let law = @bool.ispecl(@list.List([tm(c), tm(u), tm(f), tm(pc), dest, arguments[1]]),
                thm("tunneling_record_branch_at_root"))
              seq([
                @tactics.exists_tac(value), @tactics.mp_tac(law), asm_rw([]),
              ])
            })(goal)
          },
        ])),
      ])),
    ]))
}

///|
fn prove_tunneling_measure_cond_points() -> Unit raise {
  let tm = @common.tm
  let args = "∀ u : Unionfind_ptree, ∀ pc : Positive, ∀ s1 : Positive, ∀ s2 : Positive, ∀ f : (Positive) -> Num, "
  let repr = (x : String) => "unionfind_ptree_repr((u : Unionfind_ptree), (\{x} : Positive))"
  let measure = thm("tunneling_measure_cond")
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  for (name, conditions, value) in [
    ("base", "\{repr("s1")} == pc", "f(x)"),
    ("root", "!(\{repr("s1")} == pc) → \{repr("x")} == pc", "f(x) + MAX(f(s1), f(s2)) + 1"),
    ("other", "!(\{repr("x")} == pc)", "f(x)"),
  ] {
    lemma("tunneling_measure_cond_" + name,
      args + "∀ x : Positive, \{conditions} → tunneling_measure_cond(u, pc, s1, s2, f, x) == \{value}",
      seq([
        gen, rw([measure, @arith.thm("MAX")]), @tactics.repeat_tac(@class.cond_cases_tac), rw([]),
      ]))
  }
  // Use the old class equality in one direction, to transfer the root
  // test to the successor. No measure definition is unfolded here.
  lemma("tunneling_measure_cond_edge",
    args + (
      $|∀ p : Positive, ∀ x : Positive, \{repr("p")} == \{repr("x")} → f(x) < f(p) →
      $| tunneling_measure_cond(u, pc, s1, s2, f, x) < tunneling_measure_cond(u, pc, s1, s2, f, p)
    ),
    seq([
      gen, @tactics.disch_then(class_eq => @tactics.disch_then(shorter => {
        let params = [tm("(u : Unionfind_ptree)"), tm("(pc : Positive)"), tm("(s1 : Positive)"),
          tm("(s2 : Positive)"), tm("(f : (Positive) -> Num)")]
        let point = (law : String, node : String, premises : Array[@kernel.Thm]) =>
          premises.fold(
            init=@bool.ispecl(@list.List(params + [tm("(\{node} : Positive)")]), thm("tunneling_measure_cond_" + law)),
            (rule, premise) => @bool.mp(rule, premise),
          )
        let compare = (x : @kernel.Thm, p : @kernel.Thm) => seq([
          @tactics.mp_tac(shorter), rw([x, p]),
          goal => @tactics.accept_tac(@int.arith_rule(goal.1))(goal),
        ])
        let flag = tm("\{repr("s1")} == pc")
        let root = tm("\{repr("p")} == pc")
        @tactics.thenl(@class.asm_cases_tac(flag), @list.List([
          @tactics.find_assum(base => compare(point("base", "x", [base]), point("base", "p", [base])), flag),
          @tactics.find_assum(other => @tactics.thenl(@class.asm_cases_tac(root), @list.List([
            @tactics.find_assum(at_root => {
              let successor = @simp.rewrite_rule(@list.List([class_eq]))(at_root)
              compare(point("root", "x", [other, successor]), point("root", "p", [other, at_root]))
            }, root),
            @tactics.find_assum(off_root => {
              let successor = @simp.rewrite_rule(@list.List([class_eq]))(off_root)
              compare(point("other", "x", [successor]), point("other", "p", [off_root]))
            }, @bool.mk_neg(root)),
          ])), @bool.mk_neg(flag)),
        ]))
      })),
    ]))
}

///|
fn tunneling_fact(goal : @tactics.Goal, term : @kernel.Term) -> @kernel.Thm raise {
  for (_, fact) in goal.0 {
    if @basics.aconv(@kernel.concl(fact), term) {
      return fact
    }
  }
  raise Failure("missing hypothesis: " + @common.show(term))
}

///|
fn tunneling_apply(
  name : String,
  args : Array[@kernel.Term],
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  facts.fold(init=@bool.ispecl(@list.List(args), thm(name)),
    (implication, fact) => @bool.mp(implication, fact) catch {
      _ => raise Failure(name + ": " + @common.show(@kernel.concl(implication)) +
        " applied to " + @common.show(@kernel.concl(fact)))
    })
}

///|
fn tunneling_lookup(
  goal : @tactics.Goal,
  key : @kernel.Term,
) -> (@kernel.Thm, @kernel.Term) raise {
  for (_, fact) in goal.0 {
    let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(fact)) catch { _ => continue }
    if tailcall_head("ptree_get", lhs) && tailcall_head("SOME", rhs) &&
      @basics.aconv(@basics.strip_comb(lhs).1.to_array()[0], key) {
      return (fact, @kernel.rand(rhs))
    }
  }
  raise Failure("missing block lookup at " + @common.show(key))
}

///|
fn prove_tunneling_cond_at_root() -> Unit raise {
  let tm = @common.tm
  let uf = tm("(u : Unionfind_ptree)")
  let pc = tm("(pc : Positive)")
  let p = tm("(p : Positive)")
  let s1 = tm("(s1 : Positive)")
  let s2 = tm("(s2 : Positive)")
  let f = tm("(f : (Positive) -> Num)")
  let repr = (x : @kernel.Term) => linearize_mk("unionfind_ptree_repr", [uf, x])
  let bmc = thm("tunneling_branch_map_correct_2")
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = kildall_asm_rw
  let incoming = @basics.mk_eq(repr(s1), pc)
  let trans = (x : @kernel.Term, y : @kernel.Term, eq : @kernel.Thm) =>
    tunneling_apply("tunneling_union_preserves_class", [uf, pc, s1, x, y], [eq])
  let canon = (node : @kernel.Term, root : @kernel.Thm, is_canon : @kernel.Thm, distinct : @kernel.Thm) =>
    tunneling_apply("tunneling_union_preserves_canonical", [uf, pc, s1, node], [root, is_canon, distinct])
  lemma("tunneling_repr_union_1",
    (
      $|∀ u : Unionfind_ptree, ∀ a : Positive, ∀ b : Positive, ∀ x : Positive,
      $| !(unionfind_ptree_repr(u, x) == unionfind_ptree_repr(u, a)) →
      $| unionfind_ptree_repr(unionfind_ptree_union(u, a, b), x) == unionfind_ptree_repr(u, x)
    ), seq([rw([thm("unionfind_ptree_repr_union_cases")]), gen, @tactics.disch_tac, asm_rw([])]))
  lemma("tunneling_record_cond_at_root",
    (
      $|∀ func : Ltl_function, ∀ c : Ltl_code, ∀ u : Unionfind_ptree, ∀ f : (Positive) -> Num,
      $|∀ pc : Positive, ∀ cond : Condition, ∀ args : List[Mreg], ∀ s1 : Positive, ∀ s2 : Positive, ∀ bb : Ltl_bblock,
      $| tunneling_branch_map_correct_2(func, c, u, f) →
      $| ptree_get(pc, ltl_fn_code(func)) == SOME(CONS(Lcond(cond, args, s1, s2), bb)) →
      $| unionfind_ptree_repr(u, pc) == pc → unionfind_ptree_repr(u, s1) == unionfind_ptree_repr(u, s2) →
      $| tunneling_branch_map_correct_2(func, ptree_remove(pc, c),
      $|   unionfind_ptree_union(u, pc, s1), tunneling_measure_cond(u, pc, s1, s2, f))
    ),
    seq([
      gen, @tactics.disch_then(old => @tactics.disch_then(code => @tactics.disch_then(root =>
        @tactics.disch_then(equal => seq([
          rw([bmc]), @tactics.x_gen_tac(p),
          @tactics.thenl(@class.asm_cases_tac(@basics.mk_eq(p, pc)), @list.List([
            seq([
              @tactics.find_assum(p_pc => rw([p_pc, code, thm("ptree_grs")]), @basics.mk_eq(p, pc)),
              @tactics.thenl(@class.asm_cases_tac(incoming), @list.List([
                goal => {
                  let repr_pc = @bool.conjunct1(tunneling_apply("tunneling_union_repr_target", [uf, pc, s1], []))
                  let flag = tunneling_fact(goal, incoming)
                  seq([@tactics.disj1_tac, @tactics.accept_tac(@kernel.trans(repr_pc, flag))])(goal)
                },
                goal => {
                  let not_first = tunneling_fact(goal, @bool.mk_neg(incoming))
                  let not_second = @equal.subs(@list.List([equal]), not_first)
                  let not_second_old_root = @equal.subs(@list.List([@equal.sym(root)]), not_second)
                  let target = tunneling_apply("tunneling_union_repr_target", [uf, pc, s1], [])
                  let repr_pc = @bool.conjunct1(target)
                  let repr_s1 = @bool.conjunct2(target)
                  let repr_s2 = tunneling_apply("tunneling_repr_union_1", [uf, pc, s1, s2], [not_second_old_root])
                  let margs = [uf, pc, s1, s2, f]
                  let m_pc = tunneling_apply("tunneling_measure_cond_root", margs + [pc], [not_first, root])
                  let m_s1 = tunneling_apply("tunneling_measure_cond_other", margs + [s1], [not_first])
                  let m_s2 = tunneling_apply("tunneling_measure_cond_other", margs + [s2], [not_second])
                  // There is one max comparison after the three pointwise rewrites.
                  seq([
                    @tactics.disj2_tac, rw([repr_pc, repr_s1, repr_s2, equal, m_pc, m_s1, m_s2, @arith.thm("MAX")]),
                    @class.cond_cases_tac,
                    @tactics.pop_assum(compare => seq([
                      @tactics.mp_tac(compare),
                      g => @tactics.accept_tac(@int.arith_rule(g.1))(g),
                    ])),
                  ])(goal)
                },
              ])),
            ]),
            seq([
              @tactics.mp_tac(@bool.spec(p, @simp.rewrite_rule(@list.List([bmc]))(old))),
              tunneling_cases_code(tm("ptree_get((p : Positive), ltl_fn_code((func : Ltl_function)))")),
              @simp.asm_simp_tac(@list.List([thm("ptree_gro")])),
              @tactics.repeat_tac(@tactics.strip_tac),
              goal => {
                let canonical = @basics.mk_eq(repr(p), p)
                let known = (Some(tunneling_fact(goal, canonical)) catch { _ => None })
                if known is Some(is_canon) {
                  let distinct = tunneling_fact(goal, @bool.mk_neg(@basics.mk_eq(p, pc)))
                  let keep = @tactics.accept_tac(canon(p, root, is_canon, distinct))
                  return @tactics.orelse_tac(keep, seq([@tactics.disj1_tac, keep]))(goal)
                }
                let solve : @tactics.Tactic = piece => {
                  if @basics.is_eq(piece.1) {
                    let (left, right) = @kernel.dest_eq(piece.1)
                    if tailcall_head("unionfind_ptree_repr", left) && tailcall_head("unionfind_ptree_repr", right) {
                      let a = @kernel.rand(left)
                      let b = @kernel.rand(right)
                      let same = tunneling_fact(piece, @basics.mk_eq(repr(a), repr(b)))
                      return @tactics.accept_tac(trans(a, b, same))(piece)
                    }
                    return @tactics.accept_tac(tunneling_fact(piece, piece.1))(piece)
                  }
                  let parts = @basics.strip_comb(piece.1).1.to_array()
                  let x = @kernel.rand(parts[0])
                  let y = @kernel.rand(parts[1])
                  let same = tunneling_fact(piece, @basics.mk_eq(repr(y), repr(x)))
                  let before = @basics.list_mk_comb(@basics.strip_comb(piece.1).0,
                    @list.List([@basics.mk_icomb(f, x), @basics.mk_icomb(f, y)]))
                  let short = tunneling_fact(piece, before)
                  @tactics.accept_tac(tunneling_apply("tunneling_measure_cond_edge",
                    [uf, pc, s1, s2, f, y, x], [same, short]))(piece)
                }
                seq([@tactics.disj2_tac, @tactics.repeat_tac(@tactics.conj_tac), solve])(goal)
              },
            ]),
          ])),
        ]))))),
    ]))
}

///|
fn prove_tunneling_record_branches() -> Unit raise {
  let tm = @common.tm
  let asm_rw = kildall_asm_rw
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let uf = "(u : Unionfind_ptree)"
  let repr = (x : String) => "unionfind_ptree_repr(\{uf}, (\{x} : Positive))"
  let bmc = thm("tunneling_branch_map_correct_1")
  let rb = thm("tunneling_record_branch")
  let union = thm("unionfind_ptree_repr_union_cases")
  lemma("tunneling_union_repr_same_class",
    (
      $|∀ u : Unionfind_ptree, ∀ a : Positive, ∀ b : Positive,
      $| unionfind_ptree_repr(u, a) == unionfind_ptree_repr(u, b) →
      $| (∀ x : Positive, unionfind_ptree_repr(unionfind_ptree_union(u, a, b), x) == unionfind_ptree_repr(u, x))
    ),
    seq([rw([union]), gen, @tactics.disch_then(same => seq([
      gen, rw([same]), @class.cond_cases_tac, asm_rw([]),
    ]))]))
  lemma("tunneling_record_branch_preserves",
    (
      $|∀ c : Ltl_code, ∀ u : Unionfind_ptree, ∀ pc : Positive, ∀ b : Ltl_bblock,
      $| ptree_get(pc, c) == SOME(b) →
      $| (∃ f : (Positive) -> Num, tunneling_branch_map_correct_1(c, u, f)) →
      $| (∃ f : (Positive) -> Num, tunneling_branch_map_correct_1(c, tunneling_record_branch(u, pc, b), f))
    ),
    seq([
      gen, @tactics.disch_tac, @tactics.disch_then(@tactics.choose_then(old => seq([
        @tactics.assume_tac(old), tunneling_cases_block(tm("(b : Ltl_bblock)")), rw([rb]),
        @tactics.first(@list.List([
          seq([
            @tactics.exists_tac(@kernel.rand(@kernel.concl(old))), asm_rw([]), @tactics.no_tac,
          ]),
          goal => {
            let (_, body) = @basics.dest_exists(goal.1)
            let update = @basics.strip_comb(body).1.to_array()[1]
            guard tailcall_head("unionfind_ptree_union", update) else { raise Failure("expected a union") }
            let dest = @kernel.rand(update)
            let p = tm("(pc : Positive)")
            let witness = @kernel.rand(@kernel.concl(old))
            let extension = linearize_mk("tunneling_measure_branch", [tm(uf), p, dest, witness])
            let point = @bool.spec(p, @simp.rewrite_rule(@list.List([bmc]))(old))
            let root = tm("\{repr("pc")} == pc")
            @tactics.thenl(@class.asm_cases_tac(root), @list.List([
              g => {
                let (lookup, block) = tunneling_lookup(g, p)
                let law = tunneling_apply("tunneling_record_branch_at_root",
                  [tm("(c : Ltl_code)"), tm(uf), witness, p, dest, @kernel.rand(block)],
                  [old, lookup, tunneling_fact(g, root)])
                seq([@tactics.exists_tac(extension), @tactics.accept_tac(law)])(g)
              },
              g => {
                let (lookup, _) = tunneling_lookup(g, p)
                let not_root = tunneling_fact(g, @bool.mk_neg(root))
                let edge = @simp.rewrite_rule(@list.List([lookup, not_root]))(point)
                let same = @bool.conjunct1(edge)
                let identical = tunneling_apply("tunneling_union_repr_same_class", [tm(uf), p, dest], [same])
                seq([
                  @tactics.exists_tac(witness), rw([bmc, identical]),
                  @tactics.accept_tac(@simp.rewrite_rule(@list.List([bmc]))(old)),
                ])(g)
              },
            ]))(goal)
          },
        ])),
      ]))),
    ]))
  let property = "(u : Unionfind_ptree) => ∃ f : (Positive) -> Num, tunneling_branch_map_correct_1(c, u, f)"
  lemma("tunneling_record_branches_correct",
    (
      $|∀ func : Ltl_function, ∃ f : (Positive) -> Num,
      $| tunneling_branch_map_correct_1(ltl_fn_code(func), tunneling_record_branches(func), f)
    ),
    seq([
      rw([thm("tunneling_record_branches")]), @tactics.gen_tac,
      @tactics.spec_tac(tm("ltl_fn_code((func : Ltl_function))"), tm("(c : Ltl_code)")),
      @tactics.x_gen_tac(tm("(c : Ltl_code)")),
      goal => {
        let fold = @equal.beta_rule(@bool.ispecl(@list.List([
          tm("(c : Ltl_code)"), tm("tunneling_record_branch"), tm(property), tm("unionfind_ptree_empty"),
        ]), thm("tunneling_ptree_fold_invariant")))
        let step = @bool.spec(tm("(c : Ltl_code)"), thm("tunneling_record_branch_preserves"))
        @tactics.mp_tac(@bool.mp(fold, step))(goal)
      },
      @tactics.thenl(@tactics.ants_tac, @list.List([
        seq([
          @tactics.exists_tac(tm("(p : Positive) => 0")),
          rw([bmc]), gen, tunneling_cases_code(tm("ptree_get((pc : Positive), (c : Ltl_code))")),
          asm_rw([thm("unionfind_ptree_repr_empty")]),
        ]),
        rw([]),
      ])),
    ]))
}

///|
fn prove_tunneling_record_cond() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = kildall_asm_rw
  let bmc = thm("tunneling_branch_map_correct_2")
  let compat = thm("tunneling_code_compat")
  let rc = thm("tunneling_record_cond")
  let pair = [@pair.thm("FST"), @pair.thm("SND")]
  let func = tm("(func : Ltl_function)")
  let c = tm("(c : Ltl_code)")
  let uf = tm("(u : Unionfind_ptree)")
  let pc = tm("(pc : Positive)")
  let p = tm("(p : Positive)")
  let f = tm("(f : (Positive) -> Num)")
  let repr = (x : @kernel.Term) => linearize_mk("unionfind_ptree_repr", [uf, x])
  lemma("tunneling_code_compat_remove",
    "∀ func : Ltl_function, ∀ c : Ltl_code, ∀ pc : Positive, tunneling_code_compat(func, c) → tunneling_code_compat(func, ptree_remove(pc, c))",
    seq([
      rw([compat, thm("ptree_grspec")]), @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
      @tactics.disch_tac, gen, @class.cond_cases_tac,
      asm_rw([@ind_types.distinctness("option")]), @meson.asm_meson_tac(@list.List([])),
    ]))
  lemma("tunneling_branch_map_remove_existing_class",
    (
      $|∀ func : Ltl_function, ∀ c : Ltl_code, ∀ u : Unionfind_ptree, ∀ f : (Positive) -> Num,
      $|∀ pc : Positive, ∀ s : Positive,
      $| tunneling_branch_map_correct_2(func, c, u, f) → unionfind_ptree_repr(u, pc) == unionfind_ptree_repr(u, s) →
      $| tunneling_branch_map_correct_2(func, ptree_remove(pc, c), unionfind_ptree_union(u, pc, s), f)
    ),
    seq([
      gen, @tactics.disch_then(old => @tactics.disch_then(same => seq([
        rw([bmc, thm("unionfind_ptree_repr_union_cases"), same, thm("ptree_grspec")]), @tactics.x_gen_tac(p),
        @tactics.mp_tac(@bool.spec(p, @simp.rewrite_rule(@list.List([bmc]))(old))),
        tunneling_cases_code(tm("ptree_get((p : Positive), ltl_fn_code((func : Ltl_function)))")),
        asm_rw([]), @tactics.repeat_tac(@class.cond_cases_tac),
        asm_rw([]), @meson.asm_meson_tac(@list.List([])),
      ]))),
    ]))
  let step = "tunneling_record_cond(((c, u), changed), pc, b)"
  let args = "∀ func : Ltl_function, ∀ c : Ltl_code, ∀ u : Unionfind_ptree, ∀ changed : Bool, "
  let premises = "tunneling_branch_map_correct_2(func, c, u, f) → ptree_get(pc, ltl_fn_code(func)) == SOME(b) → "
  let result = "(∃ f' : (Positive) -> Num, tunneling_branch_map_correct_2(func, FST(FST(\{step})), SND(FST(\{step})), f'))"
  lemma("tunneling_record_cond_branch_map",
    args + "∀ f : (Positive) -> Num, ∀ pc : Positive, ∀ b : Ltl_bblock, " + premises + result,
    seq([
      gen, @tactics.disch_then(old => seq([
        @tactics.disch_tac, tunneling_cases_block(tm("(b : Ltl_bblock)")),
        rw([rc] + pair), @tactics.try_tac(@class.cond_cases_tac), rw(pair),
        @tactics.orelse_tac(seq([@tactics.exists_tac(f), @tactics.accept_tac(old)]), goal => {
          let (lookup, block) = tunneling_lookup(goal, pc)
          let fields = @basics.strip_comb(block).1.to_array()
          let instr = @basics.strip_comb(fields[0]).1.to_array()
          let s1 = instr[2]
          let s2 = instr[3]
          let equal = tunneling_fact(goal, @basics.mk_eq(repr(s1), repr(s2)))
          let witness = linearize_mk("tunneling_measure_cond", [uf, pc, s1, s2, f])
          let point = @simp.rewrite_rule(@list.List([lookup]))(
            @bool.spec(pc, @simp.rewrite_rule(@list.List([bmc]))(old)))
          @tactics.disj_cases_then2(
            root => seq([
              @tactics.exists_tac(witness),
              @tactics.accept_tac(tunneling_apply("tunneling_record_cond_at_root",
                [func, c, uf, f, pc, instr[0], instr[1], s1, s2, fields[1]],
                [old, lookup, root, equal])),
            ]),
            edge => {
              let same = @bool.conjunct1(@bool.conjunct2(edge))
              seq([
                @tactics.exists_tac(f),
                @tactics.accept_tac(tunneling_apply("tunneling_branch_map_remove_existing_class",
                  [func, c, uf, f, pc, s1], [old, same])),
              ])
            },
          )(point)(goal)
        }),
      ])),
    ]))
  lemma("tunneling_record_cond_correct",
    args + "∀ f : (Positive) -> Num, ∀ pc : Positive, ∀ b : Ltl_bblock, " +
      premises + "!(ptree_get(pc, c) == NONE) → " + result,
    seq([
      gen, @tactics.disch_then(old => @tactics.disch_then(lookup => seq([
        @tactics.disch_tac,
        @tactics.accept_tac(tunneling_apply("tunneling_record_cond_branch_map",
          [func, c, uf, tm("(changed : Bool)"), f, pc, tm("(b : Ltl_bblock)")], [old, lookup])),
      ]))),
    ]))
  lemma("tunneling_record_cond_compat",
    args + "∀ pc : Positive, ∀ b : Ltl_bblock, tunneling_code_compat(func, c) → tunneling_code_compat(func, FST(FST(\{step})))",
    seq([
      gen, @tactics.disch_tac, tunneling_cases_block(tm("(b : Ltl_bblock)")),
      rw([rc] + pair), @tactics.try_tac(@class.cond_cases_tac), rw(pair),
      asm_rw([]), @tactics.match_mp_tac(thm("tunneling_code_compat_remove")), asm_rw([]),
    ]))
  lemma("tunneling_record_cond_preserves",
    args + "∀ pc : Positive, ∀ b : Ltl_bblock, ptree_get(pc, ltl_fn_code(func)) == SOME(b) → tunneling_code_compat(func, c) → " +
      "(∃ f : (Positive) -> Num, tunneling_branch_map_correct_2(func, c, u, f)) → tunneling_code_compat(func, FST(FST(\{step}))) && " + result,
    seq([
      gen, @tactics.disch_then(lookup => @tactics.disch_then(ok =>
        @tactics.disch_then(@tactics.choose_then(old => {
          let params = [func, c, uf, tm("(changed : Bool)")]
          let block = tm("(b : Ltl_bblock)")
          let comp = tunneling_apply("tunneling_record_cond_compat", params + [pc, block], [ok])
          let corr = tunneling_apply("tunneling_record_cond_branch_map",
            params + [@kernel.rand(@kernel.concl(old)), pc, block], [old, lookup])
          @tactics.accept_tac(@bool.conj(comp, corr))
        })))),
    ]))
}

///|
fn prove_tunneling_record_gotos() -> Unit raise {
  let tm = @common.tm
  let cu = tunneling_cu
  let cuc = tunneling_cuc
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = kildall_asm_rw
  let bmc2 = thm("tunneling_branch_map_correct_2")
  let bmc = thm("tunneling_branch_map_correct")
  let compat = thm("tunneling_code_compat")
  let pair = [@pair.thm("FST"), @pair.thm("SND"), @pair.thm("PAIR")]
  let c = "(c : Ltl_code)"
  let func = "(func : Ltl_function)"
  let inv = ((acc : String) =>
    "(tunneling_code_compat(\{func}, FST(\{acc})) && (∃ f : (Positive) -> Num, tunneling_branch_map_correct_2(func, FST(\{acc}), SND(\{acc}), f)))")
  let find_inv = "(st : \{cuc}) => \{inv("FST(st)")}"
  let pass1 = "FST(tunneling_record_conds_1((c, u)))"
  lemma("tunneling_record_conds_1_correct",
    (
      $|∀ func : Ltl_function, ∀ c : Ltl_code, ∀ u : Unionfind_ptree, ∀ f : (Positive) -> Num,
      $| tunneling_branch_map_correct_2(func, c, u, f) → tunneling_code_compat(func, c) → \{inv(pass1)}
    ),
    seq([
      gen, @tactics.disch_tac, @tactics.disch_tac,
      @tactics.mp_tac(@equal.beta_rule(@bool.ispecl(@list.List([
        tm(c), tm("tunneling_record_cond"), tm(find_inv), tm("((\{c}, (u : Unionfind_ptree)), F)"),
      ]), thm("tunneling_ptree_fold_invariant")))),
      @tactics.thenl(@tactics.ants_tac, @list.List([
        seq([
          gen, @tactics.disch_tac,
          @tactics.mp_tac(@bool.ispecl(@list.List([
            tm(func), tm("FST(FST((a : \{cuc})))"), tm("SND(FST((a : \{cuc})))"),
            tm("SND((a : \{cuc}))"), tm("(pc : Positive)"), tm("(v : Ltl_bblock)"),
          ]), thm("tunneling_record_cond_preserves"))),
          rw(pair),
          @tactics.thenl(@tactics.ants_tac, @list.List([
            @meson.asm_meson_tac(@list.List([compat])),
            @meson.asm_meson_tac(@list.List([])),
          ])),
        ]),
        seq([
          rw(pair + [thm("tunneling_record_conds_1")]),
          @tactics.thenl(@tactics.ants_tac, @list.List([
            seq([@tactics.conj_tac, asm_rw([]),
              @tactics.exists_tac(tm("(f : (Positive) -> Num)")), asm_rw([])]),
            rw([]),
          ])),
        ]),
      ])),
    ]))
  lemma("tunneling_branch_map_correct_2_sound",
    (
      $|∀ func : Ltl_function, ∀ c : Ltl_code, ∀ u : Unionfind_ptree, ∀ f : (Positive) -> Num,
      $| tunneling_branch_map_correct_2(func, c, u, f) → tunneling_branch_map_correct(func, u, f)
    ),
    seq([
      rw([bmc, bmc2]), @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
      @tactics.disch_then(h => seq([
        @tactics.x_gen_tac(tm("(p : Positive)")), @tactics.mp_tac(@bool.spec(tm("(p : Positive)"), h)),
        tunneling_cases_code(tm("ptree_get((p : Positive), ltl_fn_code(\{func}))")),
        asm_rw([]), @meson.asm_meson_tac(@list.List([])),
      ])),
    ]))
  lemma("tunneling_record_conds_correct",
    (
      $|∀ func : Ltl_function, ∀ cu : \{cu},
      $| (∃ f : (Positive) -> Num, tunneling_branch_map_correct_2(func, FST(cu), SND(cu), f)) →
      $| tunneling_code_compat(func, FST(cu)) →
      $| (∃ f : (Positive) -> Num, tunneling_branch_map_correct(func, tunneling_record_conds(cu), f))
    ),
    seq([
      @tactics.gen_tac,
      goal => {
        let wf = @bool.ispec(tm("tunneling_measure_state"), @wf.thm("WF_MEASURE"))
        let induction = @simp.rewrite_rule(@list.List([@wf.thm("WF_IND")]))(wf)
        @tactics.match_mp_tac(induction)(goal)
      },
      @tactics.x_gen_tac(tm("(cu : \{cu})")),
      @tactics.disch_then(ih => {
        let no_measure = @simp.rewrite_rule(@list.List([@wf.thm("MEASURE")]))(ih)
        @tactics.disch_then(@tactics.choose_then(old => @tactics.disch_then(compatible => {
          let next = tm("FST(tunneling_record_conds_1((cu : \{cu})))")
          let measure = thm("tunneling_record_conds_1_decreases")
          let witnessed = @bool.ispecl(@list.List([
            tm(func), tm("FST((cu : \{cu}))"), tm("SND((cu : \{cu}))"), @kernel.rand(@kernel.concl(old)),
          ]), thm("tunneling_record_conds_1_correct"))
          let pass = @simp.rewrite_rule(@list.List(pair))(@bool.mp(@bool.mp(witnessed, old), compatible))
          seq([
            @simp.once_rewrite_tac(@list.List([thm("tunneling_record_conds_unroll")])),
            @tactics.thenl(@class.cond_cases_tac, @list.List([
              @tactics.first_assum(flag => {
                let decrease = @drule.match_mp(measure)(flag)
                let step = @bool.mp(@bool.spec(next, no_measure), decrease)
                @tactics.accept_tac(@bool.mp(@bool.mp(step, @bool.conjunct2(pass)), @bool.conjunct1(pass)))
              }),
              seq([
                @tactics.exists_tac(@kernel.rand(@kernel.concl(old))),
                @tactics.accept_tac(@drule.match_mp(thm("tunneling_branch_map_correct_2_sound"))(old)),
              ]),
            ])),
          ])
        })))
      }),
    ]))
  lemma("tunneling_record_gotos_correct_1",
    "∀ func : Ltl_function, ∃ f : (Positive) -> Num, tunneling_branch_map_correct(func, tunneling_record_gotos(func), f)",
    seq([
      rw([thm("tunneling_record_gotos")]), gen,
      @tactics.mp_tac(@bool.ispecl(@list.List([
        tm(func), tm("(ltl_fn_code(\{func}), tunneling_record_branches(func))"),
      ]), thm("tunneling_record_conds_correct"))),
      rw(pair + [compat]),
      @tactics.thenl(@tactics.ants_tac, @list.List([
        @tactics.choose_then(old => seq([
          @tactics.exists_tac(@kernel.rand(@kernel.concl(old))),
          rw([bmc2]), @tactics.x_gen_tac(tm("(p : Positive)")),
          @tactics.mp_tac(@bool.spec(tm("(p : Positive)"),
            @simp.rewrite_rule(@list.List([thm("tunneling_branch_map_correct_1")]))(old))),
          tunneling_cases_code(tm("ptree_get((p : Positive), ltl_fn_code(\{func}))")),
          asm_rw([]), @meson.asm_meson_tac(@list.List([])),
        ]))(@bool.spec(tm(func), thm("tunneling_record_branches_correct"))),
        rw([]),
      ])),
    ]))
  lemma("tunneling_record_gotos_correct",
    (
      $|∀ func : Ltl_function, ∀ pc : Positive,
      $| (match ptree_get(pc, ltl_fn_code(func)) {
      $|   SOME(CONS(Lbranch(s), b)) => tunneling_branch_target(func, pc) == pc ||
      $|    (tunneling_branch_target(func, pc) == tunneling_branch_target(func, s) &&
      $|      tunneling_count_gotos(func, s) < tunneling_count_gotos(func, pc));
      $|   SOME(CONS(Lcond(cond, args, s1, s2), b)) => tunneling_branch_target(func, pc) == pc ||
      $|    (tunneling_branch_target(func, pc) == tunneling_branch_target(func, s1) &&
      $|     tunneling_branch_target(func, pc) == tunneling_branch_target(func, s2) &&
      $|      tunneling_count_gotos(func, s1) < tunneling_count_gotos(func, pc) &&
      $|      tunneling_count_gotos(func, s2) < tunneling_count_gotos(func, pc));
      $|   other => tunneling_branch_target(func, pc) == pc
      $| })
    ),
    seq([
      @tactics.gen_tac, rw([thm("tunneling_branch_target"), thm("tunneling_count_gotos")]),
      @tactics.mp_tac(@class.select_rule(@bool.spec(tm(func), thm("tunneling_record_gotos_correct_1")))),
      rw([bmc]),
    ]))
}

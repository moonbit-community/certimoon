// PTree_Properties.cardinal and cardinal_remove from CompCert's lib/Maps.v.
// Copyright INRIA. The source is available under the LGPL, version 2.1
// or later, and the INRIA Non-Commercial License Agreement.
// Both are used by the termination proof of backend/Tunneling.v. The size
// equations count the values directly in the canonical tree representation.
// tunneling_tree_size_xelements connects that count to Coq's list length.

///|
fn define_tunneling_ptree() -> Unit raise {
  def("tunneling_tree_size",
    (
      $|(tunneling_tree_size : (Ptree_tree'[A]) -> Num)(Node001(r)) == tunneling_tree_size(r) &&
      $| tunneling_tree_size(Node010(v)) == 1 &&
      $| tunneling_tree_size(Node011(v, r)) == 1 + tunneling_tree_size(r) &&
      $| tunneling_tree_size(Node100(l)) == tunneling_tree_size(l) &&
      $| tunneling_tree_size(Node101(l, r)) == tunneling_tree_size(l) + tunneling_tree_size(r) &&
      $| tunneling_tree_size(Node110(l, v)) == tunneling_tree_size(l) + 1 &&
      $| tunneling_tree_size(Node111(l, v, r)) == tunneling_tree_size(l) + 1 + tunneling_tree_size(r)
    ))
  def("tunneling_cardinal",
    "(tunneling_cardinal : (Ptree_tree[A]) -> Num)(Empty) == 0 && tunneling_cardinal(Nodes(m)) == tunneling_tree_size(m)")
}

///|
fn prove_tunneling_ptree() -> Unit raise {
  let size = thm("tunneling_tree_size")
  let card = thm("tunneling_cardinal")
  let xelts = thm("ptree_xelements'")
  let len = @lists.thm("LENGTH")
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let num_arith : @tactics.Tactic = goal =>
    @tactics.accept_tac(@int.arith_rule(goal.1))(goal)
  let arith = [
    @int.arith_rule(@common.tm("∀ x : Num, ∀ y : Num, ∀ z : Num, (x + y) + z == x + (y + z)")),
    @int.arith_rule(@common.tm("∀ x : Num, (x + 0 == x) && (0 + x == x) && (SUC(x) == 1 + x)")),
  ]
  let induction = seq([@tactics.match_mp_tac(thm("ptree_tree'_induct")), @tactics.repeat_tac(@tactics.strip_tac)])
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  lemma("tunneling_tree_size_xelements",
    (
      $|∀ m : Ptree_tree'[A], ∀ p : Positive, ∀ tail : List[(Positive, A)],
      $| LENGTH(ptree_xelements'(m, p, tail)) == tunneling_tree_size(m) + LENGTH(tail)
    ),
    seq([
      induction, gen, asm_rw([size, xelts, len] + arith),
      num_arith,
    ]))
  lemma("tunneling_cardinal_elements",
    "∀ m : Ptree_tree[A], tunneling_cardinal(m) == LENGTH(ptree_elements(m))",
    seq([gen, cases_on("m", "Ptree_tree[A]", "ptree_tree"),
      rw([card, thm("ptree_elements"), thm("tunneling_tree_size_xelements"), len] + arith)]))
  lemma("tunneling_cardinal_node",
    (
      $|∀ l : Ptree_tree[A], ∀ v : Option[A], ∀ r : Ptree_tree[A],
      $| tunneling_cardinal(ptree_node(l, v, r)) ==
      $| tunneling_cardinal(l) + (match v { NONE => 0; SOME(x) => 1 }) + tunneling_cardinal(r)
    ),
    seq([gen, cases_on("l", "Ptree_tree[A]", "ptree_tree"), cases_on("v", "Option[A]", "option"),
      cases_on("r", "Ptree_tree[A]", "ptree_tree"), rw([thm("ptree_node"), card, size] + arith)]))
  let node = thm("tunneling_cardinal_node")
  lemma("tunneling_cardinal_rem'",
    (
      $|∀ m : Ptree_tree'[A], ∀ p : Positive,
      $| tunneling_cardinal(ptree_rem'(p, m)) +
      $|  (match ptree_get'(p, m) { NONE => 0; SOME(x) => 1 }) == tunneling_tree_size(m)
    ),
    seq([
      induction, gen,
      cases_on("p", "Positive", "positive"),
      rw([size, thm("ptree_rem'"), thm("ptree_get'"), node, card] + arith),
      @tactics.try_tac(num_arith),
      goal => {
        let steps : Array[@tactics.Tactic] = []
        let positive = @kernel.type_of(@common.tm("XH"))
        for key in @kernel.frees(goal.1) {
          if @kernel.type_of(key) != positive { continue }
          for (_, ih) in goal.0 {
            let fact = @bool.spec(key, ih)
            steps.push(@tactics.mp_tac(fact))
          }
        }
        steps.push(num_arith)
        seq(steps)(goal)
      },
    ]))
  lemma("tunneling_cardinal_remove_count",
    (
      $|∀ p : Positive, ∀ m : Ptree_tree[A],
      $| tunneling_cardinal(ptree_remove(p, m)) +
      $|  (match ptree_get(p, m) { NONE => 0; SOME(x) => 1 }) == tunneling_cardinal(m)
    ),
    seq([gen, cases_on("m", "Ptree_tree[A]", "ptree_tree"),
      rw([thm("ptree_get"), thm("ptree_remove"), card, thm("tunneling_cardinal_rem'")] + arith)]))
  let count = thm("tunneling_cardinal_remove_count")
  let elements = @equal.gsym(thm("tunneling_cardinal_elements"))
  let remove_count = (success : Bool) => seq([
    rw([elements]), gen,
    @tactics.mp_tac(@bool.ispecl(@list.List([
      @common.tm("(p : Positive)"), @common.tm("(m : Ptree_tree[A])"),
    ]), count)),
    if success {
      @tactics.disch_then(cardinal => seq([
        @tactics.disch_tac, @tactics.mp_tac(cardinal), asm_rw([]), num_arith,
      ]))
    } else {
      seq([
        kildall_split("ptree_get((p : Positive), (m : Ptree_tree[A]))", "option"),
        asm_rw([]), num_arith,
      ])
    },
  ])
  lemma("tunneling_cardinal_remove",
    "∀ p : Positive, ∀ m : Ptree_tree[A], ∀ x : A, ptree_get(p, m) == SOME(x) → LENGTH(ptree_elements(ptree_remove(p, m))) < LENGTH(ptree_elements(m))",
    remove_count(true))
  lemma("tunneling_cardinal_remove_le",
    "∀ p : Positive, ∀ m : Ptree_tree[A], LENGTH(ptree_elements(ptree_remove(p, m))) <= LENGTH(ptree_elements(m))",
    remove_count(false))
}

///|
fn prove_tunneling_ptree_fold() -> Unit raise {
  let tm = @common.tm
  let pair = "(Positive, A)"
  let step = "((a : B) => (kv : \{pair}) => (f : (B, Positive, A) -> B)(a, FST(kv), SND(kv)))"
  let predicate = "(P : (B) -> Bool)"
  let valid = (l : String) => "∀ kv : \{pair}, MEM(kv, \{l}) → (∀ a : B, \{predicate}(a) → P((f : (B, Positive, A) -> B)(a, FST(kv), SND(kv))))"
  let fold_left = thm("fold_left")
  lemma("tunneling_fold_left_invariant",
    (
      $|∀ f : (B, Positive, A) -> B, ∀ P : (B) -> Bool, ∀ l : List[\{pair}],
      $| (\{valid("l")}) → (∀ a : B, P(a) → P(fold_left(\{step}, l, a)))
    ),
    seq([
      @tactics.gen_tac, @tactics.gen_tac,
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        rw([fold_left]),
        seq([
          rw([fold_left, @lists.thm("MEM")]),
          @tactics.disch_then(members => seq([
            @tactics.gen_tac, @tactics.disch_then(inv => @tactics.first_assum(ih => {
              let a = tm("(a : B)")
              let h = tm("(h : \{pair})")
              let updated = tm("(f : (B, Positive, A) -> B)((a : B), FST((h : \{pair})), SND((h : \{pair})))")
              let allowed = @simp.rewrite_rule(@list.List([]))(@bool.spec(h, members))
              let next = @bool.mp(@bool.spec(a, allowed), inv)
              @tactics.thenl(@tactics.subgoal_then(tm(valid("(t : List[\{pair}])")),
                tail => seq([
                  @tactics.mp_tac(@bool.mp(@bool.spec(updated, @bool.mp(ih, tail)), next)),
                  rw([]),
                ])), @list.List([
                  @meson.asm_meson_tac(@list.List([members])),
                ]))
            })),
          ])),
        ]),
      ])),
    ]))
  lemma("tunneling_ptree_fold_invariant",
    (
      $|∀ c : Ptree_tree[A], ∀ f : (B, Positive, A) -> B, ∀ P : (B) -> Bool, ∀ a : B,
      $| (∀ a : B, ∀ pc : Positive, ∀ v : A, ptree_get(pc, c) == SOME(v) → P(a) → P(f(a, pc, v))) →
      $| P(a) → P(ptree_fold(f, c, a))
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(allowed => seq([
        rw([thm("ptree_fold_spec")]),
        @tactics.mp_tac(@bool.ispecl(@list.List([
          tm("(f : (B, Positive, A) -> B)"), tm(predicate),
          tm("ptree_elements((c : Ptree_tree[A]))"),
        ]), thm("tunneling_fold_left_invariant"))),
        @tactics.thenl(@tactics.ants_tac, @list.List([
          seq([
            @tactics.gen_tac,
            @tactics.struct_cases_tac(@bool.ispec(tm("(kv : \{pair})"), @pair.thm("PAIR_SURJECTIVE"))),
            rw([@pair.thm("FST"), @pair.thm("SND")]),
            @meson.asm_meson_tac(@list.List([allowed, thm("ptree_elements_complete")])),
          ]),
          @tactics.disch_then(fold => @tactics.accept_tac(@bool.spec(tm("(a : B)"), fold))),
        ])),
      ])),
    ]))
}

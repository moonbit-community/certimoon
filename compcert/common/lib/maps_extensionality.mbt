// CompCert's lib/Maps.v (v3.18), extensionality of canonical positive trees.
// Copyright INRIA. Distributed under the GNU Lesser General Public License,
// version 2.1 or later, and under the INRIA Non-Commercial License Agreement.
// The traversal lemmas preserve key order when mapping bindings' values.

///|
fn prove_maps_extensionality() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let induct = theorem => seq([@tactics.match_mp_tac(theorem), strip])
  let asm_rw = (ts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(ts))
  let get_raw = thm("ptree_get'")
  let get = thm("ptree_get")
  let cases = (s : String, name : String) =>
    @tactics.struct_cases_tac(@bool.ispec(tm(s), @ind_types.cases(name)))
  let by_rule = rule => @tactics.first_assum(h => @tactics.match_mp_tac(rule(h)))
  let take = (v : @kernel.Term) => @tactics.exists_tac(v)
  let key = tm("(witness_key : Positive)")
  let value = tm("(witness_value : A)")
  let choose = tac => @tactics.x_choose_then(key)(@tactics.x_choose_then(value)(h => seq([
    @tactics.assume_tac(h), tac,
  ])))
  let witness_raw : @tactics.Tactic = goal => {
    let (_, body) = @basics.dest_exists(goal.1)
    let (_, body) = @basics.dest_exists(body)
    let (lhs, _) = @kernel.dest_eq(body)
    let (_, args) = @basics.strip_comb(lhs)
    let (ctor, fields) = @basics.strip_comb(args.unsafe_nth(1))
    guard ctor is Const(name, _) else { raise Failure("expected a tree constructor") }
    if name == "Node001" || name == "Node100" || name == "Node101" {
      let bit = if name == "Node001" { "XI" } else { "XO" }
      let subtree = fields.head().unwrap()
      return @tactics.first_assum(h => {
        let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(h))
        let (head, args) = @basics.strip_comb(lhs)
        guard head is Const("ptree_get'", _) && args.unsafe_nth(1) == subtree &&
          rhs is Comb(Const("SOME", _), chosen) else { raise Failure("expected the subtree witness") }
        let term = @kernel.mk_comb(tm(bit), args.unsafe_nth(0))
        seq([take(term), take(chosen), asm_rw([get_raw])])
      })(goal)
    }
    let index = if name == "Node110" || name == "Node111" { 1 } else { 0 }
    seq([take(tm("XH")), take(fields.unsafe_nth(index)), rw([get_raw])])(goal)
  }
  let _ = lemma("ptree_tree'_not_empty",
    "∀ m : Ptree_tree'[A], ∃ i : Positive, ∃ v : A, ptree_get'(i, m) == SOME(v)",
    seq([induct(thm("ptree_tree'_induct")), witness_raw]))
  let witness = thm("ptree_tree'_not_empty")
  let lift = (k : String, i : @kernel.Term) => {
    let head = tm(k)
    if k == "XH" { head } else { @kernel.mk_comb(head, i) }
  }
  let get_at = (i : @kernel.Term, raw : Bool) => @tactics.first_assum(h => {
    let e = @bool.spec(i, h)
    let (lhs, _) = @kernel.dest_eq(@kernel.concl(e))
    let (head, _) = @basics.strip_comb(lhs)
    let expected = if raw { "ptree_get'" } else { "ptree_get" }
    guard head is Const(name, _) && name == expected else { raise Failure("expected agreement of lookups") }
    @tactics.mp_tac(e)
  })
  let distinct = @ind_types.distinctness("option")
  let injective = @ind_types.injectivity("option")
  let wrong_shape : @tactics.Tactic = goal => {
    let (l, r) = @kernel.dest_eq(goal.1)
    let (lh, ls) = @basics.strip_comb(l)
    let (rh, rs) = @basics.strip_comb(r)
    guard lh is Const(lname, _) && rh is Const(rname, _) && lname != rname else {
      raise Failure("expected incompatible tree constructors")
    }
    for index, selector in ["XO", "XH", "XI"] {
      let lhas = lname[4 + index] == '1'
      let rhas = rname[4 + index] == '1'
      if lhas != rhas {
        if index == 1 {
          let at = get_at(tm("XH"), true)
          return seq([at, rw([get_raw, distinct])])(goal)
        }
        let fields = if lhas { ls } else { rs }
        let offset = if index == 0 { 0 } else { fields.length() - 1 }
        let proof = @bool.ispec(fields.unsafe_nth(offset), witness)
        return choose(seq([
          get_at(lift(selector, key), true),
          asm_rw([get_raw, distinct, @equal.gsym(distinct)]),
        ]))(proof)(goal)
      }
    }
    raise Failure("expected a missing subtree or value")
  }
  let same_shape = seq([
    rw([@ind_types.injectivity("ptree_tree'")]), strip,
    @tactics.first(@list.List([
      seq([get_at(tm("XH"), true), rw([get_raw, injective]), @tactics.disch_then(h => @tactics.accept_tac(h))]),
      seq([by_rule(h => h), @tactics.gen_tac, goal => {
        let (left, _) = @kernel.dest_eq(goal.1)
        let (_, args) = @basics.strip_comb(left)
        let i = args.head().unwrap()
        @tactics.first(@list.List(["XO", "XI"].map(k =>
          seq([get_at(lift(k, i), true), rw([get_raw]), @tactics.disch_then(h => @tactics.accept_tac(h))]),
        )))(goal)
      }]),
    ])),
  ])
  let _ = lemma("ptree_extensionality'",
    "∀ m : Ptree_tree'[A], ∀ n : Ptree_tree'[A], (∀ i : Positive, ptree_get'(i, m) == ptree_get'(i, n)) → m == n",
    seq([
      induct(thm("ptree_tree'_induct")),
      @tactics.pop_assum(h => @tactics.mp_tac(h)), cases("(n : Ptree_tree'[A])", "ptree_tree'"),
      @tactics.disch_tac, @tactics.first(@list.List([wrong_shape, same_shape])),
    ]))
  let _ = lemma("ptree_extensionality",
    "∀ m : Ptree_tree[A], ∀ n : Ptree_tree[A], (∀ i : Positive, ptree_get(i, m) == ptree_get(i, n)) → m == n",
    seq([
      gens, cases("(m : Ptree_tree[A])", "ptree_tree"), cases("(n : Ptree_tree[A])", "ptree_tree"),
      @tactics.disch_tac,
      @tactics.first(@list.List([
        @tactics.refl_tac,
        seq([rw([@ind_types.injectivity("ptree_tree")]),
          @tactics.match_mp_tac(thm("ptree_extensionality'")),
          @tactics.gen_tac, goal => {
            let (l, _) = @kernel.dest_eq(goal.1)
            let (_, args) = @basics.strip_comb(l)
            seq([get_at(args.unsafe_nth(0), false), rw([get]), @tactics.disch_then(h => @tactics.accept_tac(h))])(goal)
          },
        ]),
        goal => {
          let (l, r) = @kernel.dest_eq(goal.1)
          let t = if l is Comb(Const("Nodes", _), a) { a }
            else if r is Comb(Const("Nodes", _), a) { a }
            else { raise Failure("expected a nonempty tree") }
          let specialize = @tactics.first_x_assum(h => {
            let equation = @bool.spec(key, h)
            @tactics.mp_tac(@simp.rewrite_rule(@list.List([get]))(equation))
          })
          choose(seq([
            specialize, asm_rw([distinct]),
            @tactics.try_tac(@tactics.disch_then(h => @tactics.contr_tac(
              @simp.rewrite_rule(@list.List([distinct]))(@equal.sym(h)),
            ))),
          ]))(@bool.ispec(t, witness))(goal)
        },
      ])),
    ]))
  let map = "MAP((binding : (Positive, A)) => (FST(binding), f(SND(binding))))"
  let mapping = [@lists.thm("MAP"), @pair.thm("FST"), @pair.thm("SND")]
  let _ = lemma("ptree_xelements'_map1",
    "∀ f : (A) -> B, ∀ m : Ptree_tree'[A], ∀ i : Positive, ∀ tail : List[(Positive, A)], ptree_xelements'(ptree_map1'(f, m), i, \{map}(tail)) == \{map}(ptree_xelements'(m, i, tail))",
    seq([@tactics.gen_tac, induct(thm("ptree_tree'_induct")),
      rw([thm("ptree_map1'"), thm("ptree_xelements'")] + mapping),
      goal => {
        let backward = goal.0.map(a => @equal.gsym(a.1)).to_array()
        rw(backward + mapping)(goal)
      },
    ]))
  let _ = lemma("ptree_elements_map1",
    "∀ f : (A) -> B, ∀ m : Ptree_tree[A], ptree_elements(ptree_map1(f, m)) == \{map}(ptree_elements(m))",
    seq([gens, cases("(m : Ptree_tree[A])", "ptree_tree"),
      asm_rw([thm("ptree_map1"), thm("ptree_elements"), @equal.gsym(thm("ptree_xelements'_map1"))] + mapping),
    ]))
}

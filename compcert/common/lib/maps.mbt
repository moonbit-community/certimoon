// CompCert's lib/Maps.v (v3.18), module PTree: finite maps keyed by
// positive numbers, as binary tries. This file has the representation and
// the basic operations (Maps.v lines 178-432): `tree'`, `tree`, the `Node`
// smart constructor, `empty`, `get`, `set`, `remove`, and their good
// variable properties.
//
// Differences from Coq:
// - PTree.x is ptree_x: the types are ptree_tree' and ptree_tree, the
//   operations ptree_get', ptree_set0, ... (the constructors Node001 ...
//   Node111, Empty and Nodes keep their names);
// - `remove'` is `Eval cbv [rem' Node] in rem'`, a partial evaluation for
//   speed with the same equations, so ptree_remove calls ptree_rem'
//   directly;
// - `peq i j` in gsspec and grspec is HOL's `i == j`.

///|
fn define_maps_ptree() -> Unit raise {
  // the nonempty trees: NodeXYZ has a left subtree if X, a value if Y, a
  // right subtree if Z
  let _ = datatype(
    "ptree_tree'",
    "enum Ptree_tree' { Node001(Ptree_tree'); Node010(A); Node011(A, Ptree_tree'); Node100(Ptree_tree'); Node101(Ptree_tree', Ptree_tree'); Node110(Ptree_tree', A); Node111(Ptree_tree', A, Ptree_tree') }",
  )
  let _ = datatype("ptree_tree", "enum Ptree_tree { Empty; Nodes(Ptree_tree'[A]) }")
  let t = "Ptree_tree[A]"
  let _ = def(
    "ptree_node",
    "(ptree_node : (\{t}, Option[A], \{t}) -> \{t})(Empty, NONE, Empty) == Empty && ptree_node(Empty, NONE, Nodes(r)) == Nodes(Node001(r)) && ptree_node(Empty, SOME(x), Empty) == Nodes(Node010(x)) && ptree_node(Empty, SOME(x), Nodes(r)) == Nodes(Node011(x, r)) && ptree_node(Nodes(l), NONE, Empty) == Nodes(Node100(l)) && ptree_node(Nodes(l), NONE, Nodes(r)) == Nodes(Node101(l, r)) && ptree_node(Nodes(l), SOME(x), Empty) == Nodes(Node110(l, x)) && ptree_node(Nodes(l), SOME(x), Nodes(r)) == Nodes(Node111(l, x, r))",
  )
  let _ = def("ptree_empty", "(ptree_empty : \{t}) == Empty")
  let _ = def(
    "ptree_get'",
    "(ptree_get' : (Positive, Ptree_tree'[A]) -> Option[A])(XH, Node001(m)) == NONE && ptree_get'(XH, Node010(x)) == SOME(x) && ptree_get'(XH, Node011(x, m)) == SOME(x) && ptree_get'(XH, Node100(m)) == NONE && ptree_get'(XH, Node101(m, n)) == NONE && ptree_get'(XH, Node110(m, x)) == SOME(x) && ptree_get'(XH, Node111(m, x, n)) == SOME(x) && ptree_get'(XO(q), Node001(m)) == NONE && ptree_get'(XO(q), Node010(x)) == NONE && ptree_get'(XO(q), Node011(x, m)) == NONE && ptree_get'(XO(q), Node100(m)) == ptree_get'(q, m) && ptree_get'(XO(q), Node101(m, n)) == ptree_get'(q, m) && ptree_get'(XO(q), Node110(m, x)) == ptree_get'(q, m) && ptree_get'(XO(q), Node111(m, x, n)) == ptree_get'(q, m) && ptree_get'(XI(q), Node001(m)) == ptree_get'(q, m) && ptree_get'(XI(q), Node010(x)) == NONE && ptree_get'(XI(q), Node011(x, m)) == ptree_get'(q, m) && ptree_get'(XI(q), Node100(m)) == NONE && ptree_get'(XI(q), Node101(n, m)) == ptree_get'(q, m) && ptree_get'(XI(q), Node110(n, x)) == NONE && ptree_get'(XI(q), Node111(n, x, m)) == ptree_get'(q, m)",
  )
  let _ = def(
    "ptree_get",
    "(ptree_get : (Positive, \{t}) -> Option[A])(p, Empty) == NONE && ptree_get(p, Nodes(m)) == ptree_get'(p, m)",
  )
  let _ = def(
    "ptree_set0",
    "(ptree_set0 : (Positive, A) -> Ptree_tree'[A])(XH, x) == Node010(x) && ptree_set0(XO(q), x) == Node100(ptree_set0(q, x)) && ptree_set0(XI(q), x) == Node001(ptree_set0(q, x))",
  )
  let _ = def(
    "ptree_set'",
    "(ptree_set' : (Positive, A, Ptree_tree'[A]) -> Ptree_tree'[A])(XH, x, Node001(r)) == Node011(x, r) && ptree_set'(XH, x, Node010(y)) == Node010(x) && ptree_set'(XH, x, Node011(y, r)) == Node011(x, r) && ptree_set'(XH, x, Node100(l)) == Node110(l, x) && ptree_set'(XH, x, Node101(l, r)) == Node111(l, x, r) && ptree_set'(XH, x, Node110(l, y)) == Node110(l, x) && ptree_set'(XH, x, Node111(l, y, r)) == Node111(l, x, r) && ptree_set'(XO(q), x, Node001(r)) == Node101(ptree_set0(q, x), r) && ptree_set'(XO(q), x, Node010(y)) == Node110(ptree_set0(q, x), y) && ptree_set'(XO(q), x, Node011(y, r)) == Node111(ptree_set0(q, x), y, r) && ptree_set'(XO(q), x, Node100(l)) == Node100(ptree_set'(q, x, l)) && ptree_set'(XO(q), x, Node101(l, r)) == Node101(ptree_set'(q, x, l), r) && ptree_set'(XO(q), x, Node110(l, y)) == Node110(ptree_set'(q, x, l), y) && ptree_set'(XO(q), x, Node111(l, y, r)) == Node111(ptree_set'(q, x, l), y, r) && ptree_set'(XI(q), x, Node001(r)) == Node001(ptree_set'(q, x, r)) && ptree_set'(XI(q), x, Node010(y)) == Node011(y, ptree_set0(q, x)) && ptree_set'(XI(q), x, Node011(y, r)) == Node011(y, ptree_set'(q, x, r)) && ptree_set'(XI(q), x, Node100(l)) == Node101(l, ptree_set0(q, x)) && ptree_set'(XI(q), x, Node101(l, r)) == Node101(l, ptree_set'(q, x, r)) && ptree_set'(XI(q), x, Node110(l, y)) == Node111(l, y, ptree_set0(q, x)) && ptree_set'(XI(q), x, Node111(l, y, r)) == Node111(l, y, ptree_set'(q, x, r))",
  )
  let _ = def(
    "ptree_set",
    "(ptree_set : (Positive, A, \{t}) -> \{t})(p, x, Empty) == Nodes(ptree_set0(p, x)) && ptree_set(p, x, Nodes(m)) == Nodes(ptree_set'(p, x, m))",
  )
  let _ = def(
    "ptree_rem'",
    "(ptree_rem' : (Positive, Ptree_tree'[A]) -> \{t})(XH, Node001(r)) == Nodes(Node001(r)) && ptree_rem'(XH, Node010(y)) == Empty && ptree_rem'(XH, Node011(y, r)) == Nodes(Node001(r)) && ptree_rem'(XH, Node100(l)) == Nodes(Node100(l)) && ptree_rem'(XH, Node101(l, r)) == Nodes(Node101(l, r)) && ptree_rem'(XH, Node110(l, y)) == Nodes(Node100(l)) && ptree_rem'(XH, Node111(l, y, r)) == Nodes(Node101(l, r)) && ptree_rem'(XO(q), Node001(r)) == Nodes(Node001(r)) && ptree_rem'(XO(q), Node010(y)) == Nodes(Node010(y)) && ptree_rem'(XO(q), Node011(y, r)) == Nodes(Node011(y, r)) && ptree_rem'(XO(q), Node100(l)) == ptree_node(ptree_rem'(q, l), NONE, Empty) && ptree_rem'(XO(q), Node101(l, r)) == ptree_node(ptree_rem'(q, l), NONE, Nodes(r)) && ptree_rem'(XO(q), Node110(l, y)) == ptree_node(ptree_rem'(q, l), SOME(y), Empty) && ptree_rem'(XO(q), Node111(l, y, r)) == ptree_node(ptree_rem'(q, l), SOME(y), Nodes(r)) && ptree_rem'(XI(q), Node001(r)) == ptree_node(Empty, NONE, ptree_rem'(q, r)) && ptree_rem'(XI(q), Node010(y)) == Nodes(Node010(y)) && ptree_rem'(XI(q), Node011(y, r)) == ptree_node(Empty, SOME(y), ptree_rem'(q, r)) && ptree_rem'(XI(q), Node100(l)) == Nodes(Node100(l)) && ptree_rem'(XI(q), Node101(l, r)) == ptree_node(Nodes(l), NONE, ptree_rem'(q, r)) && ptree_rem'(XI(q), Node110(l, y)) == Nodes(Node110(l, y)) && ptree_rem'(XI(q), Node111(l, y, r)) == ptree_node(Nodes(l), SOME(y), ptree_rem'(q, r))",
  )
  let _ = def(
    "ptree_remove",
    "(ptree_remove : (Positive, \{t}) -> \{t})(p, Empty) == Empty && ptree_remove(p, Nodes(m)) == ptree_rem'(p, m)",
  )
}

///|
fn prove_maps_ptree() -> Unit raise {
  let pos_induct = thm("positive_induct")
  let pos_cases = thm("positive_cases")
  let pos_distinct = thm("positive_distinct")
  let pos_inj = thm("positive_inj")
  let tree_ne_cases = @ind_types.cases("ptree_tree'")
  let tree_cases = @ind_types.cases("ptree_tree")
  let option_cases = @ind_types.cases("option")
  let cases_of = (v : String, ty : String, th : @kernel.Thm) => @tactics.struct_cases_tac(
    @bool.spec(tm("(" + v + " : " + ty + ")"), th),
  )
  let pos = (v : String) => cases_of(v, "Positive", pos_cases)
  let tree_ne = (v : String) => cases_of(v, "Ptree_tree'[A]", tree_ne_cases)
  let tree = (v : String) => cases_of(v, "Ptree_tree[A]", tree_cases)
  let opt = (v : String) => cases_of(v, "Option[A]", option_cases)
  // `induct` strips the hypothesis `!(i == j)` into the assumptions, and a
  // case split on j rewrites only the goal: put it back first
  let unhyp = @tactics.pop_assum(th => @tactics.mp_tac(th))
  let get_ne = thm("ptree_get'")
  let get = thm("ptree_get")
  let set0 = thm("ptree_set0")
  let set_ne = thm("ptree_set'")
  let set = thm("ptree_set")
  let node = thm("ptree_node")
  let rem_ne = thm("ptree_rem'")
  let remove = thm("ptree_remove")
  let _ = lemma(
    "ptree_gempty",
    "∀ i : Positive, ptree_get(i, (ptree_empty : Ptree_tree[A])) == NONE",
    rw([thm("ptree_empty"), get]),
  )
  let _ = lemma(
    "ptree_gEmpty",
    "∀ i : Positive, ptree_get(i, (Empty : Ptree_tree[A])) == NONE",
    rw([get]),
  )
  let gss0 = lemma(
    "ptree_gss0",
    "∀ p : Positive, ∀ x : A, ptree_get'(p, ptree_set0(p, x)) == SOME(x)",
    seq([induct(pos_induct), asm_rw([get_ne, set0])]),
  )
  let gso0 = lemma(
    "ptree_gso0",
    "∀ p : Positive, ∀ q : Positive, ∀ x : A, !(p == q) → ptree_get'(p, ptree_set0(q, x)) == NONE",
    seq([
      induct(pos_induct),
      unhyp,
      pos("q"),
      rw([get_ne, set0, pos_distinct, pos_inj]),
      strip(),
      asm_simp([]),
    ]),
  )
  let gss_ne = lemma(
    "ptree_gss'",
    "∀ i : Positive, ∀ x : A, ∀ m : Ptree_tree'[A], ptree_get'(i, ptree_set'(i, x, m)) == SOME(x)",
    seq([induct(pos_induct), tree_ne("m"), asm_rw([get_ne, set_ne, gss0])]),
  )
  let gss = lemma(
    "ptree_gss",
    "∀ i : Positive, ∀ x : A, ∀ m : Ptree_tree[A], ptree_get(i, ptree_set(i, x, m)) == SOME(x)",
    seq([strip(), tree("m"), rw([get, set, gss0, gss_ne])]),
  )
  let gso_ne = lemma(
    "ptree_gso'",
    "∀ i : Positive, ∀ j : Positive, ∀ x : A, ∀ m : Ptree_tree'[A], !(i == j) → ptree_get'(i, ptree_set'(j, x, m)) == ptree_get'(i, m)",
    seq([
      induct(pos_induct),
      unhyp,
      pos("j"),
      tree_ne("m"),
      rw([get_ne, set_ne, pos_distinct, pos_inj]),
      strip(),
      asm_simp([gso0]),
    ]),
  )
  let gso = lemma(
    "ptree_gso",
    "∀ i : Positive, ∀ j : Positive, ∀ x : A, ∀ m : Ptree_tree[A], !(i == j) → ptree_get(i, ptree_set(j, x, m)) == ptree_get(i, m)",
    seq([strip(), tree("m"), asm_simp([get, set, gso0, gso_ne])]),
  )
  let _ = lemma(
    "ptree_gsspec",
    "∀ i : Positive, ∀ j : Positive, ∀ x : A, ∀ m : Ptree_tree[A], ptree_get(i, ptree_set(j, x, m)) == (if i == j { SOME(x) } else { ptree_get(i, m) })",
    seq([strip(), @class.cond_cases_tac, asm_simp([gss, gso])]),
  )
  // Coq states gNode with a match on i: here it is one equation per case
  let gnode = lemma(
    "ptree_gNode",
    "∀ l : Ptree_tree[A], ∀ x : Option[A], ∀ r : Ptree_tree[A], ∀ j : Positive, ptree_get(XH, ptree_node(l, x, r)) == x && ptree_get(XO(j), ptree_node(l, x, r)) == ptree_get(j, l) && ptree_get(XI(j), ptree_node(l, x, r)) == ptree_get(j, r)",
    seq([strip(), tree("l"), opt("x"), tree("r"), rw([node, get, get_ne])]),
  )
  let grs_ne = lemma(
    "ptree_grs'",
    "∀ i : Positive, ∀ m : Ptree_tree'[A], ptree_get(i, ptree_rem'(i, m)) == NONE",
    seq([induct(pos_induct), tree_ne("m"), asm_rw([rem_ne, get, get_ne, gnode])]),
  )
  let grs = lemma(
    "ptree_grs",
    "∀ i : Positive, ∀ m : Ptree_tree[A], ptree_get(i, ptree_remove(i, m)) == NONE",
    seq([strip(), tree("m"), rw([remove, get, grs_ne])]),
  )
  let gro_ne = lemma(
    "ptree_gro'",
    "∀ i : Positive, ∀ j : Positive, ∀ m : Ptree_tree'[A], !(i == j) → ptree_get(i, ptree_rem'(j, m)) == ptree_get'(i, m)",
    seq([
      induct(pos_induct),
      unhyp,
      pos("j"),
      tree_ne("m"),
      rw([rem_ne, get, get_ne, gnode, pos_distinct, pos_inj]),
      strip(),
      asm_simp([]),
    ]),
  )
  let gro = lemma(
    "ptree_gro",
    "∀ i : Positive, ∀ j : Positive, ∀ m : Ptree_tree[A], !(i == j) → ptree_get(i, ptree_remove(j, m)) == ptree_get(i, m)",
    seq([strip(), tree("m"), asm_simp([remove, get, gro_ne])]),
  )
  let _ = lemma(
    "ptree_grspec",
    "∀ i : Positive, ∀ j : Positive, ∀ m : Ptree_tree[A], ptree_get(i, ptree_remove(j, m)) == (if i == j { NONE } else { ptree_get(i, m) })",
    seq([strip(), @class.cond_cases_tac, asm_simp([grs, gro])]),
  )
}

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
// - EMap (lines 1419–1473) needs no functor argument. EQUALITY_TYPE.t
//   and EMap.elt are the type variable K, EMap.t A is K -> A, and
//   EQUALITY_TYPE.eq and EMap.elt_eq are HOL equality. EMap.x is emap_x.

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

///|
/// Maps.v, module PTree continued (lines 745-1232): prev, map, map1,
/// elements and fold, with their get and fold_left characterizations.
/// Not yet ported: tree_case, tree_rec, tree_rec2 and tree_ind with the
/// extensionality lemmas, gsident, set2, BOOLEAN_EQUALITY,
/// prev_append_inj, map_filter1, filter1, combine, and the remaining
/// elements lemmas (elements_keys_norepet through elements_remove).
/// maps_elements.mbt proves elements_correct and elements_complete.
fn define_maps_ptree_map() -> Unit raise {
  let t = "Ptree_tree[A]"
  let tn = "Ptree_tree'[A]"
  let _ = def(
    "prev_append",
    "(prev_append : (Positive, Positive) -> Positive)(XH, j) == j && prev_append(XI(i), j) == prev_append(i, XI(j)) && prev_append(XO(i), j) == prev_append(i, XO(j))",
  )
  let _ = def("prev", "∀ i : Positive, prev(i) == prev_append(i, XH)")
  let _ = def(
    "ptree_map'",
    "(ptree_map' : ((Positive, A) -> B, \{tn}, Positive) -> Ptree_tree'[B])(f, Node001(r), i) == Node001(ptree_map'(f, r, XI(i))) && ptree_map'(f, Node010(x), i) == Node010(f(prev(i), x)) && ptree_map'(f, Node011(x, r), i) == Node011(f(prev(i), x), ptree_map'(f, r, XI(i))) && ptree_map'(f, Node100(l), i) == Node100(ptree_map'(f, l, XO(i))) && ptree_map'(f, Node101(l, r), i) == Node101(ptree_map'(f, l, XO(i)), ptree_map'(f, r, XI(i))) && ptree_map'(f, Node110(l, x), i) == Node110(ptree_map'(f, l, XO(i)), f(prev(i), x)) && ptree_map'(f, Node111(l, x, r), i) == Node111(ptree_map'(f, l, XO(i)), f(prev(i), x), ptree_map'(f, r, XI(i)))",
  )
  let _ = def(
    "ptree_map",
    "(ptree_map : ((Positive, A) -> B, \{t}) -> Ptree_tree[B])(f, Empty) == Empty && ptree_map(f, Nodes(m)) == Nodes(ptree_map'(f, m, XH))",
  )
  let _ = def(
    "ptree_map1'",
    "(ptree_map1' : ((A) -> B, \{tn}) -> Ptree_tree'[B])(f, Node001(r)) == Node001(ptree_map1'(f, r)) && ptree_map1'(f, Node010(x)) == Node010(f(x)) && ptree_map1'(f, Node011(x, r)) == Node011(f(x), ptree_map1'(f, r)) && ptree_map1'(f, Node100(l)) == Node100(ptree_map1'(f, l)) && ptree_map1'(f, Node101(l, r)) == Node101(ptree_map1'(f, l), ptree_map1'(f, r)) && ptree_map1'(f, Node110(l, x)) == Node110(ptree_map1'(f, l), f(x)) && ptree_map1'(f, Node111(l, x, r)) == Node111(ptree_map1'(f, l), f(x), ptree_map1'(f, r))",
  )
  let _ = def(
    "ptree_map1",
    "(ptree_map1 : ((A) -> B, \{t}) -> Ptree_tree[B])(f, Empty) == Empty && ptree_map1(f, Nodes(m)) == Nodes(ptree_map1'(f, m))",
  )
  let kv = "List[(Positive, A)]"
  let _ = def(
    "ptree_xelements'",
    "(ptree_xelements' : (\{tn}, Positive, \{kv}) -> \{kv})(Node001(r), i, k) == ptree_xelements'(r, XI(i), k) && ptree_xelements'(Node010(x), i, k) == CONS((prev(i), x), k) && ptree_xelements'(Node011(x, r), i, k) == CONS((prev(i), x), ptree_xelements'(r, XI(i), k)) && ptree_xelements'(Node100(l), i, k) == ptree_xelements'(l, XO(i), k) && ptree_xelements'(Node101(l, r), i, k) == ptree_xelements'(l, XO(i), ptree_xelements'(r, XI(i), k)) && ptree_xelements'(Node110(l, x), i, k) == ptree_xelements'(l, XO(i), CONS((prev(i), x), k)) && ptree_xelements'(Node111(l, x, r), i, k) == ptree_xelements'(l, XO(i), CONS((prev(i), x), ptree_xelements'(r, XI(i), k)))",
  )
  let _ = def(
    "ptree_elements",
    "(ptree_elements : (\{t}) -> \{kv})(Empty) == NIL && ptree_elements(Nodes(m)) == ptree_xelements'(m, XH, NIL)",
  )
  let _ = def(
    "ptree_xelements",
    "(ptree_xelements : (\{t}, Positive) -> \{kv})(Empty, i) == NIL && ptree_xelements(Nodes(m), i) == ptree_xelements'(m, i, NIL)",
  )
  let _ = def(
    "ptree_fold'",
    "(ptree_fold' : ((B, Positive, A) -> B, Positive, \{tn}, B) -> B)(f, i, Node001(r), v) == ptree_fold'(f, XI(i), r, v) && ptree_fold'(f, i, Node010(x), v) == f(v, prev(i), x) && ptree_fold'(f, i, Node011(x, r), v) == ptree_fold'(f, XI(i), r, f(v, prev(i), x)) && ptree_fold'(f, i, Node100(l), v) == ptree_fold'(f, XO(i), l, v) && ptree_fold'(f, i, Node101(l, r), v) == ptree_fold'(f, XI(i), r, ptree_fold'(f, XO(i), l, v)) && ptree_fold'(f, i, Node110(l, x), v) == f(ptree_fold'(f, XO(i), l, v), prev(i), x) && ptree_fold'(f, i, Node111(l, x, r), v) == ptree_fold'(f, XI(i), r, f(ptree_fold'(f, XO(i), l, v), prev(i), x))",
  )
  let _ = def(
    "ptree_fold",
    "(ptree_fold : ((B, Positive, A) -> B, \{t}, B) -> B)(f, Empty, v) == v && ptree_fold(f, Nodes(m), v) == ptree_fold'(f, XH, m, v)",
  )
  let _ = def(
    "ptree_fold1'",
    "(ptree_fold1' : ((B, A) -> B, \{tn}, B) -> B)(f, Node001(r), v) == ptree_fold1'(f, r, v) && ptree_fold1'(f, Node010(x), v) == f(v, x) && ptree_fold1'(f, Node011(x, r), v) == ptree_fold1'(f, r, f(v, x)) && ptree_fold1'(f, Node100(l), v) == ptree_fold1'(f, l, v) && ptree_fold1'(f, Node101(l, r), v) == ptree_fold1'(f, r, ptree_fold1'(f, l, v)) && ptree_fold1'(f, Node110(l, x), v) == f(ptree_fold1'(f, l, v), x) && ptree_fold1'(f, Node111(l, x, r), v) == ptree_fold1'(f, r, f(ptree_fold1'(f, l, v), x))",
  )
  let _ = def(
    "ptree_fold1",
    "(ptree_fold1 : ((B, A) -> B, \{t}, B) -> B)(f, Empty, v) == v && ptree_fold1(f, Nodes(m), v) == ptree_fold1'(f, m, v)",
  )
}

///|
fn prove_maps_ptree_map() -> Unit raise {
  let pos_induct = thm("positive_induct")
  let tree_ne_induct = thm("ptree_tree'_induct")
  let pos_cases = thm("positive_cases")
  let tree_ne_cases = @ind_types.cases("ptree_tree'")
  let tree_cases = @ind_types.cases("ptree_tree")
  let cases_of = (v : String, ty : String, th : @kernel.Thm) => @tactics.struct_cases_tac(
    @bool.spec(tm("(" + v + " : " + ty + ")"), th),
  )
  let pos = (v : String) => cases_of(v, "Positive", pos_cases)
  let tree_ne = (v : String) => cases_of(v, "Ptree_tree'[A]", tree_ne_cases)
  let tree = (v : String) => cases_of(v, "Ptree_tree[A]", tree_cases)
  let prev_append = thm("prev_append")
  let prev = thm("prev")
  let get_ne = thm("ptree_get'")
  let get = thm("ptree_get")
  let option_map = thm("option_map")
  let prev_append_prev = lemma(
    "prev_append_prev",
    "∀ i : Positive, ∀ j : Positive, prev(prev_append(i, j)) == prev_append(j, i)",
    seq([induct(pos_induct), asm_rw([prev_append]), rw([prev])]),
  )
  let prev_involutive = lemma(
    "prev_involutive",
    "∀ i : Positive, prev(prev(i)) == i",
    seq([
      @tactics.gen_tac,
      @tactics.mp_tac(@bool.spec(tm("XH"), @bool.spec(tm("(i : Positive)"), prev_append_prev))),
      rw([prev_append]),
      rw([prev]),
    ]),
  )
  let map_ne = thm("ptree_map'")
  let gmap_ne = lemma(
    "ptree_gmap'",
    "∀ f : (Positive, A) -> B, ∀ i : Positive, ∀ j : Positive, ∀ m : Ptree_tree'[A], ptree_get'(i, ptree_map'(f, m, j)) == option_map(f(prev(prev_append(i, j))), ptree_get'(i, m))",
    seq([@tactics.gen_tac, induct(pos_induct), tree_ne("m"), asm_rw([get_ne, map_ne, option_map, prev_append])]),
  )
  let _ = lemma(
    "ptree_gmap",
    "∀ f : (Positive, A) -> B, ∀ i : Positive, ∀ m : Ptree_tree[A], ptree_get(i, ptree_map(f, m)) == option_map(f(i), ptree_get(i, m))",
    seq([
      strip(),
      tree("m"),
      rw([get, thm("ptree_map"), option_map, gmap_ne, @equal.gsym(prev), prev_involutive]),
    ]),
  )
  let gmap1_ne = lemma(
    "ptree_gmap1'",
    "∀ f : (A) -> B, ∀ m : Ptree_tree'[A], ∀ i : Positive, ptree_get'(i, ptree_map1'(f, m)) == option_map(f, ptree_get'(i, m))",
    seq([@tactics.gen_tac, induct(tree_ne_induct), pos("i"), asm_rw([get_ne, thm("ptree_map1'"), option_map])]),
  )
  let _ = lemma(
    "ptree_gmap1",
    "∀ f : (A) -> B, ∀ i : Positive, ∀ m : Ptree_tree[A], ptree_get(i, ptree_map1(f, m)) == option_map(f, ptree_get(i, m))",
    seq([strip(), tree("m"), rw([get, thm("ptree_map1"), option_map, gmap1_ne])]),
  )
  let fold_left = thm("fold_left")
  let pairs = [@pair.thm("FST"), @pair.thm("SND")]
  // the induction hypotheses, from the elements back to the folds
  let back_ih = @tactics.rule_assum_tac(th => @equal.gsym(th))
  let step = "(a : B) => (p : (Positive, A)) => f(a, FST(p), SND(p))"
  let fold_ne = lemma(
    "ptree_fold'_xelements'",
    "∀ f : (B, Positive, A) -> B, ∀ m : Ptree_tree'[A], ∀ i : Positive, ∀ v : B, ∀ l : List[(Positive, A)], fold_left(\{step}, l, ptree_fold'(f, i, m, v)) == fold_left(\{step}, ptree_xelements'(m, i, l), v)",
    seq([@tactics.gen_tac, induct(tree_ne_induct), asm_rw([thm("ptree_fold'"), thm("ptree_xelements'"), fold_left] + pairs), back_ih, asm_rw([fold_left] + pairs)]),
  )
  let _ = lemma(
    "ptree_fold_spec",
    "∀ f : (B, Positive, A) -> B, ∀ v : B, ∀ m : Ptree_tree[A], ptree_fold(f, m, v) == fold_left(\{step}, ptree_elements(m), v)",
    seq([
      strip(),
      tree("m"),
      rw([thm("ptree_fold"), thm("ptree_elements"), fold_left, @equal.gsym(fold_ne)]),
    ]),
  )
  let step1 = "(a : B) => (p : (Positive, A)) => f(a, SND(p))"
  let fold1_ne = lemma(
    "ptree_fold1'_xelements'",
    "∀ f : (B, A) -> B, ∀ m : Ptree_tree'[A], ∀ i : Positive, ∀ v : B, ∀ l : List[(Positive, A)], fold_left(\{step1}, l, ptree_fold1'(f, m, v)) == fold_left(\{step1}, ptree_xelements'(m, i, l), v)",
    seq([
      @tactics.gen_tac,
      induct(tree_ne_induct),
      asm_rw([thm("ptree_fold1'"), thm("ptree_xelements'"), fold_left] + pairs),
      back_ih,
      asm_rw([fold_left] + pairs),
    ]),
  )
  let _ = lemma(
    "ptree_fold1_spec",
    "∀ f : (B, A) -> B, ∀ v : B, ∀ m : Ptree_tree[A], ptree_fold1(f, m, v) == fold_left(\{step1}, ptree_elements(m), v)",
    seq([
      strip(),
      tree("m"),
      rw([thm("ptree_fold1"), thm("ptree_elements"), fold_left, @equal.gsym(fold1_ne)]),
    ]),
  )
}

///|
/// Maps.v, module PMap (lines 1236-1309): total maps keyed by positive
/// numbers, a default value and a PTree. PMap.x is pmap_x; set2 (which
/// needs PTree.set2) is not ported yet.
fn define_maps_pmap() -> Unit raise {
  let t = "(A, Ptree_tree[A])"
  let _ = def("pmap_init", "∀ x : A, (pmap_init : (A) -> \{t})(x) == (x, ptree_empty)")
  let _ = def(
    "pmap_get",
    "∀ i : Positive, ∀ m : \{t}, pmap_get(i, m) == (match ptree_get(i, SND(m)) { SOME(x) => x; NONE => FST(m) })",
  )
  let _ = def(
    "pmap_set",
    "∀ i : Positive, ∀ x : A, ∀ m : \{t}, pmap_set(i, x, m) == (FST(m), ptree_set(i, x, SND(m)))",
  )
  let _ = def(
    "pmap_map",
    "∀ f : (A) -> B, ∀ m : \{t}, pmap_map(f, m) == (f(FST(m)), ptree_map1(f, SND(m)))",
  )
}

///|
fn prove_maps_pmap() -> Unit raise {
  let t = "(A, Ptree_tree[A])"
  let get = thm("pmap_get")
  let set = thm("pmap_set")
  let pairs = [@pair.thm("FST"), @pair.thm("SND")]
  let gss = lemma(
    "pmap_gss",
    "∀ i : Positive, ∀ x : A, ∀ m : \{t}, pmap_get(i, pmap_set(i, x, m)) == x",
    rw([get, set, thm("ptree_gss")] + pairs),
  )
  let gso = lemma(
    "pmap_gso",
    "∀ i : Positive, ∀ j : Positive, ∀ x : A, ∀ m : \{t}, !(i == j) → pmap_get(i, pmap_set(j, x, m)) == pmap_get(i, m)",
    seq([strip(), asm_simp([get, set, thm("ptree_gso")] + pairs)]),
  )
  let _ = lemma(
    "pmap_gi",
    "∀ i : Positive, ∀ x : A, pmap_get(i, (pmap_init(x) : \{t})) == x",
    rw([get, thm("pmap_init"), thm("ptree_gempty")] + pairs),
  )
  let _ = lemma(
    "pmap_gsspec",
    "∀ i : Positive, ∀ j : Positive, ∀ x : A, ∀ m : \{t}, pmap_get(i, pmap_set(j, x, m)) == (if i == j { x } else { pmap_get(i, m) })",
    seq([strip(), @class.cond_cases_tac, asm_simp([gss, gso])]),
  )
  let _ = lemma(
    "pmap_gsident",
    "∀ i : Positive, ∀ j : Positive, ∀ m : \{t}, pmap_get(j, pmap_set(i, pmap_get(i, m), m)) == pmap_get(j, m)",
    seq([strip(), @class.asm_cases_tac(tm("(i : Positive) == j")), asm_simp([gss, gso])]),
  )
  let _ = lemma(
    "pmap_gmap",
    "∀ f : (A) -> B, ∀ i : Positive, ∀ m : \{t}, pmap_get(i, pmap_map(f, m)) == f(pmap_get(i, m))",
    seq([
      strip(),
      rw([get, thm("pmap_map"), thm("ptree_gmap1")] + pairs),
      @tactics.spec_tac(tm("ptree_get(i, SND((m : \{t})))"), tm("(opt : Option[A])")),
      @tactics.gen_tac,
      @tactics.struct_cases_tac(@bool.spec(tm("(opt : Option[A])"), @ind_types.cases("option"))),
      rw([thm("option_map")]),
    ]),
  )
}

///|
/// Maps.v, functor IMap (lines 1313-1376): total maps keyed by a type with
/// an injection into positive. IMap(X).x is imap_x, which takes X.index
/// as its first argument (init and map do not use it); X.index_inj is a
/// hypothesis of gso and gsspec. set2 waits for PMap.set2.
fn define_maps_imap() -> Unit raise {
  let t = "(A, Ptree_tree[A])"
  let _ = def("imap_init", "∀ x : A, (imap_init : (A) -> \{t})(x) == pmap_init(x)")
  let _ = def(
    "imap_get",
    "∀ index : (K) -> Positive, ∀ i : K, ∀ m : \{t}, imap_get(index, i, m) == pmap_get(index(i), m)",
  )
  let _ = def(
    "imap_set",
    "∀ index : (K) -> Positive, ∀ i : K, ∀ v : A, ∀ m : \{t}, imap_set(index, i, v, m) == pmap_set(index(i), v, m)",
  )
  let _ = def(
    "imap_map",
    "∀ f : (A) -> B, ∀ m : \{t}, (imap_map(f, m) : (B, Ptree_tree[B])) == pmap_map(f, m)",
  )
}

///|
fn prove_maps_imap() -> Unit raise {
  let t = "(A, Ptree_tree[A])"
  let ix = "∀ index : (K) -> Positive, "
  let inj = "(∀ x : K, ∀ y : K, index(x) == index(y) → x == y) → "
  let defs = [thm("imap_init"), thm("imap_get"), thm("imap_set"), thm("imap_map")]
  let _ = lemma(
    "imap_gi",
    ix + "∀ x : A, ∀ i : K, imap_get(index, i, (imap_init(x) : \{t})) == x",
    rw(defs + [thm("pmap_gi")]),
  )
  let _ = lemma(
    "imap_gss",
    ix + "∀ i : K, ∀ x : A, ∀ m : \{t}, imap_get(index, i, imap_set(index, i, x, m)) == x",
    rw(defs + [thm("pmap_gss")]),
  )
  let _ = lemma(
    "imap_gso",
    ix + inj + "(∀ i : K, ∀ j : K, ∀ x : A, ∀ m : \{t}, !(i == j) → imap_get(index, i, imap_set(index, j, x, m)) == imap_get(index, i, m))",
    seq([rw(defs), meson([thm("pmap_gso")])]),
  )
  let _ = lemma(
    "imap_gsspec",
    ix + inj + "(∀ i : K, ∀ j : K, ∀ x : A, ∀ m : \{t}, imap_get(index, i, imap_set(index, j, x, m)) == (if i == j { x } else { imap_get(index, i, m) }))",
    seq([
      rw(defs + [thm("pmap_gsspec")]),
      strip(),
      @class.cond_cases_tac,
      @class.cond_cases_tac,
      @meson.asm_meson_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "imap_gmap",
    ix + "∀ f : (A) -> B, ∀ i : K, ∀ m : \{t}, imap_get(index, i, imap_map(f, m)) == f(imap_get(index, i, m))",
    rw(defs + [thm("pmap_gmap")]),
  )
}

///|
fn define_maps_emap() -> Unit raise {
  let m = "(K) -> A"
  let _ = def(
    "emap_init",
    "∀ x : A, emap_init(x) == ((i : K) => x)",
  )
  let _ = def(
    "emap_get",
    "∀ i : K, ∀ m : \{m}, emap_get(i, m) == m(i)",
  )
  let _ = def(
    "emap_set",
    "∀ i : K, ∀ x : A, ∀ m : \{m}, emap_set(i, x, m) == ((j : K) => if j == i { x } else { m(j) })",
  )
  let _ = def(
    "emap_map",
    "∀ f : (A) -> B, ∀ m : \{m}, emap_map(f, m) == ((i : K) => f(m(i)))",
  )
}

///|
fn prove_maps_emap() -> Unit raise {
  let m = "(K) -> A"
  let get = thm("emap_get")
  let set = thm("emap_set")
  let _ = lemma(
    "emap_gi",
    "∀ i : K, ∀ x : A, emap_init(x, i) == x",
    rw([thm("emap_init")]),
  )
  let _ = lemma(
    "emap_gss",
    "∀ i : K, ∀ x : A, ∀ m : \{m}, emap_set(i, x, m, i) == x",
    rw([set]),
  )
  let _ = lemma(
    "emap_gso",
    "∀ i : K, ∀ j : K, ∀ x : A, ∀ m : \{m}, !(i == j) → emap_set(j, x, m, i) == m(i)",
    seq([strip(), asm_rw([set])]),
  )
  let _ = lemma(
    "emap_gsspec",
    "∀ i : K, ∀ j : K, ∀ x : A, ∀ m : \{m}, emap_get(i, emap_set(j, x, m)) == (if i == j { x } else { emap_get(i, m) })",
    rw([get, set]),
  )
  let _ = lemma(
    "emap_gsident",
    "∀ i : K, ∀ j : K, ∀ m : \{m}, emap_get(j, emap_set(i, emap_get(i, m), m)) == emap_get(j, m)",
    seq([strip(), rw([get, set]), @class.cond_cases_tac, subst_vars(), asm_rw([])]),
  )
  let _ = lemma(
    "emap_gmap",
    "∀ f : (A) -> B, ∀ i : K, ∀ m : \{m}, emap_get(i, emap_map(f, m)) == f(emap_get(i, m))",
    rw([get, thm("emap_map")]),
  )
}

///|
/// Maps.v, module ZIndexed and ZMap := IMap(ZIndexed) (lines 1378-1396).
/// ZIndexed.index is zindexed_index, by cases on the sign since Z is HOL's
/// Int; ZMap.x is zmap_x, imap_x at zindexed_index, with imap's lemmas at
/// zindexed_index_inj. The helpers z_pos_neg_cases (Coq's destruct on a
/// Z) and zindexed_index_z0, zindexed_index_zpos and zindexed_index_zneg
/// (Coq's computation of index) stand for Z's constructors.
fn define_maps_zmap() -> Unit raise {
  let _ = def(
    "zindexed_index",
    "∀ z : Int, zindexed_index(z) == (if z == int_of_num(0) { XH } else { if int_of_num(0) < z { XO(pos_of_succ_nat(num_of_int(z) - 1)) } else { XI(pos_of_succ_nat(num_of_int(-z) - 1)) } })",
  )
  let t = "(A, Ptree_tree[A])"
  let _ = def("zmap_init", "∀ x : A, (zmap_init : (A) -> \{t})(x) == imap_init(x)")
  let _ = def(
    "zmap_get",
    "∀ i : Int, ∀ m : \{t}, zmap_get(i, m) == imap_get(zindexed_index, i, m)",
  )
  let _ = def(
    "zmap_set",
    "∀ i : Int, ∀ v : A, ∀ m : \{t}, zmap_set(i, v, m) == imap_set(zindexed_index, i, v, m)",
  )
  let _ = def(
    "zmap_map",
    "∀ f : (A) -> B, ∀ m : \{t}, (zmap_map(f, m) : (B, Ptree_tree[B])) == imap_map(f, m)",
  )
}

///|
fn prove_maps_zmap() -> Unit raise {
  let index = thm("zindexed_index")
  let zpos = thm("zpos")
  let zneg = thm("zneg")
  let pos = thm("pos_to_num_pos")
  let back = thm("pos_of_succ_nat_to_num")
  let p = tm("(p : Positive)")
  let nonzero = @drule.match_mp(arith_rule("∀ n : Num, 0 < n → (n == 0) == false"))(@bool.spec(p, pos))
  let succ = @simp.rewrite_rule(ths([arith_rule("∀ k : Num, k + 1 == SUC(k)")]))(thm("pos_to_num_of_succ_nat"))
  let cases = lemma(
    "z_pos_neg_cases",
    "∀ z : Int, z == int_of_num(0) || (∃ p : Positive, z == zpos(p)) || (∃ p : Positive, z == zneg(p))",
    seq([
      @tactics.gen_tac,
      @tactics.mp_tac(@bool.ispec(tm("(z : Int)"), @int.thm("INT_IMAGE"))),
      strip(),
      subst_vars(),
      @tactics.struct_cases_tac(@bool.ispec(tm("(n : Num)"), @nums.thm("num_CASES"))),
      rw([zpos, zneg, @int.thm("INT_OF_NUM_EQ"), @int.thm("INT_NEG_EQ_0"), @int.thm("INT_EQ_NEG2"), @nums.thm("NOT_SUC")]),
      meson([succ]),
    ]),
  )
  let z0 = lemma("zindexed_index_z0", "zindexed_index(int_of_num(0)) == XH", rw([index]))
  let ip = lemma(
    "zindexed_index_zpos",
    "∀ p : Positive, zindexed_index(zpos(p)) == XO(p)",
    seq([
      @tactics.gen_tac,
      rw([index, zpos, @int.thm("INT_OF_NUM_EQ"), @int.thm("INT_OF_NUM_LT"), @int.thm("NUM_OF_INT_OF_NUM"), nonzero, back, pos]),
    ]),
  )
  let ineg = lemma(
    "zindexed_index_zneg",
    "∀ p : Positive, zindexed_index(zneg(p)) == XI(p)",
    seq([
      @tactics.gen_tac,
      rw([
        index,
        zneg,
        @int.thm("INT_NEG_EQ_0"),
        @int.thm("INT_OF_NUM_EQ"),
        int_arith_rule("∀ n : Num, (int_of_num(0) < -int_of_num(n)) == false"),
        @int.thm("INT_NEG_NEG"),
        @int.thm("NUM_OF_INT_OF_NUM"),
        nonzero,
        back,
      ]),
    ]),
  )
  let pinj = @ind_types.injectivity("positive")
  let pdist = @ind_types.distinctness("positive")
  let inj = lemma(
    "zindexed_index_inj",
    "∀ x : Int, ∀ y : Int, zindexed_index(x) == zindexed_index(y) → x == y",
    seq([
      @tactics.gen_tac,
      @tactics.strip_assume_tac(@bool.ispec(tm("(x : Int)"), cases)),
      @tactics.gen_tac,
      @tactics.strip_assume_tac(@bool.ispec(tm("(y : Int)"), cases)),
      subst_vars(),
      rw([z0, ip, ineg, pinj, pdist]),
      meson([]),
    ]),
  )
  let t = "(A, Ptree_tree[A])"
  let zdefs = [thm("zmap_init"), thm("zmap_get"), thm("zmap_set"), thm("zmap_map")]
  let at_inj = (name : String) => @bool.mp(@bool.ispec(tm("zindexed_index"), thm(name)), inj)
  let _ = lemma(
    "zmap_gi",
    "∀ x : A, ∀ i : Int, zmap_get(i, (zmap_init(x) : \{t})) == x",
    rw(zdefs + [thm("imap_gi")]),
  )
  let _ = lemma(
    "zmap_gss",
    "∀ i : Int, ∀ x : A, ∀ m : \{t}, zmap_get(i, zmap_set(i, x, m)) == x",
    rw(zdefs + [thm("imap_gss")]),
  )
  let _ = lemma(
    "zmap_gso",
    "∀ i : Int, ∀ j : Int, ∀ x : A, ∀ m : \{t}, !(i == j) → zmap_get(i, zmap_set(j, x, m)) == zmap_get(i, m)",
    seq([rw(zdefs), meson([at_inj("imap_gso")])]),
  )
  let _ = lemma(
    "zmap_gsspec",
    "∀ i : Int, ∀ j : Int, ∀ x : A, ∀ m : \{t}, zmap_get(i, zmap_set(j, x, m)) == (if i == j { x } else { zmap_get(i, m) })",
    rw(zdefs + [at_inj("imap_gsspec")]),
  )
  let _ = lemma(
    "zmap_gmap",
    "∀ f : (A) -> B, ∀ i : Int, ∀ m : \{t}, zmap_get(i, zmap_map(f, m)) == f(zmap_get(i, m))",
    rw(zdefs + [thm("imap_gmap")]),
  )
}

///|
/// Maps.v, module Tree_Properties (lines 1915-1975): of_list builds a tree
/// from a list of bindings. PTree_Properties.x is ptree_x; Coq's local
/// assertions REC are the lemmas ptree_in_of_list_rec,
/// ptree_of_list_dom_rec and ptree_of_list_norepet_rec. Not yet ported:
/// of_list_elements. The relation between two maps built from lists is
/// in maps_related.mbt.
fn define_maps_ptree_of_list() -> Unit raise {
  let _ = def(
    "ptree_of_list",
    "∀ l : List[(Positive, A)], ptree_of_list(l) == fold_left((m : Ptree_tree[A]) => (kv : (Positive, A)) => ptree_set(FST(kv), SND(kv), m), l, ptree_empty)",
  )
}

///|
fn prove_maps_ptree_of_list() -> Unit raise {
  let f = "((m : Ptree_tree[A]) => (kv : (Positive, A)) => ptree_set(FST(kv), SND(kv), m))"
  let fold_left = thm("fold_left")
  let of_list = thm("ptree_of_list")
  let mem = @lists.thm("MEM")
  let map = @lists.thm("MAP")
  let pairs = [@pair.thm("FST"), @pair.thm("SND"), @pair.thm("PAIR_EQ")]
  let gsspec = thm("ptree_gsspec")
  let gempty = thm("ptree_gempty")
  let option_inj = @ind_types.injectivity("option")
  let option_distinct = @ind_types.distinctness("option")
  // the head of the list is a pair (k1, v1)
  let head_pair = seq([
    @tactics.struct_cases_tac(@bool.ispec(tm("(h : (Positive, A))"), @pair.thm("PAIR_SURJECTIVE"))),
    rw([fold_left, mem, map] + pairs),
  ])
  let in_rec = lemma(
    "ptree_in_of_list_rec",
    "∀ l : List[(Positive, A)], ∀ m : Ptree_tree[A], ∀ k : Positive, ∀ v : A, ptree_get(k, fold_left(\{f}, l, m)) == SOME(v) → MEM((k, v), l) || ptree_get(k, m) == SOME(v)",
    seq([
      @lists.list_induct_tac,
      rw([fold_left, mem]),
      seq([
          head_pair,
          strip(),
          @tactics.first_x_assum(ih => @tactics.first_x_assum(h => @tactics.mp_tac(@drule.match_mp(ih)(h)))),
          rw([gsspec]),
          @class.cond_cases_tac,
          asm_rw([option_inj]),
          meson([]),
        ]),
    ]),
  )
  let _ = lemma(
    "ptree_in_of_list",
    "∀ l : List[(Positive, A)], ∀ k : Positive, ∀ v : A, ptree_get(k, ptree_of_list(l)) == SOME(v) → MEM((k, v), l)",
    seq([rw([of_list]), meson([in_rec, gempty, option_distinct])]),
  )
  let dom_rec = lemma(
    "ptree_of_list_dom_rec",
    "∀ l : List[(Positive, A)], ∀ m : Ptree_tree[A], ∀ k : Positive, MEM(k, MAP(FST, l)) || (∃ v : A, ptree_get(k, m) == SOME(v)) → (∃ v : A, ptree_get(k, fold_left(\{f}, l, m)) == SOME(v))",
    seq([
      @lists.list_induct_tac,
      rw([fold_left, mem, map]),
      seq([
          head_pair,
          strip(),
          @tactics.first_x_assum(@tactics.match_mp_tac),
          rw([gsspec]),
          @class.cond_cases_tac,
          asm_rw([option_inj]),
          meson([]),
        ]),
    ]),
  )
  let _ = lemma(
    "ptree_of_list_dom",
    "∀ l : List[(Positive, A)], ∀ k : Positive, MEM(k, MAP(FST, l)) → (∃ v : A, ptree_get(k, ptree_of_list(l)) == SOME(v))",
    seq([rw([of_list]), meson([dom_rec])]),
  )
  let unchanged = lemma(
    "ptree_of_list_unchanged",
    "∀ l : List[(Positive, A)], ∀ m : Ptree_tree[A], ∀ k : Positive, !MEM(k, MAP(FST, l)) → ptree_get(k, fold_left(\{f}, l, m)) == ptree_get(k, m)",
    seq([
      @lists.list_induct_tac,
      rw([fold_left, mem, map]),
      seq([head_pair, rw([@class.thm("DE_MORGAN_THM")]), strip(), asm_simp([thm("ptree_gso")])]),
    ]),
  )
  let _ = lemma(
    "ptree_of_list_unique",
    "∀ k : Positive, ∀ v : A, ∀ l1 : List[(Positive, A)], ∀ l2 : List[(Positive, A)], !MEM(k, MAP(FST, l2)) → ptree_get(k, ptree_of_list(APPEND(l1, CONS((k, v), l2)))) == SOME(v)",
    seq([strip(), rw([of_list, thm("fold_left_app"), fold_left] + pairs), asm_simp([unchanged, thm("ptree_gss")])]),
  )
  let norepet_cons = thm("list_norepet_cons_iff")
  let norepet_rec = lemma(
    "ptree_of_list_norepet_rec",
    "∀ l : List[(Positive, A)], ∀ m : Ptree_tree[A], ∀ k : Positive, ∀ v : A, list_norepet(MAP(FST, l)) → MEM((k, v), l) → ptree_get(k, fold_left(\{f}, l, m)) == SOME(v)",
    seq([
      @lists.list_induct_tac,
      rw([fold_left, mem]),
      seq([
          head_pair,
          rw([norepet_cons]),
          strip(),
          // strip splits the cases (k, v) == (k1, v1) and MEM((k, v), t)
          subst_vars(),
          asm_simp([unchanged, thm("ptree_gss")]),
        ]),
    ]),
  )
  let _ = lemma(
    "ptree_of_list_norepet",
    "∀ l : List[(Positive, A)], ∀ k : Positive, ∀ v : A, list_norepet(MAP(FST, l)) → MEM((k, v), l) → ptree_get(k, ptree_of_list(l)) == SOME(v)",
    seq([rw([of_list]), meson([norepet_rec])]),
  )
}

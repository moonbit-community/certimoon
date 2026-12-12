// CompCert's common/Unityping.v (v3.18), by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the GNU Lesser
// General Public License, version 2.1 or later.
//
// The base type algebra is a HOL type parameter A with HOL equality.
// Only makeassign and solve need the explicit default value. The map
// records known types. The queue holds pairs with neither type known.

///|
let uni_env : String = "Unityping_typenv[A]"

///|
let uni_queue : String = "List[(Positive, Positive)]"

///|
fn define_unityping() -> Unit raise {
  let env = uni_env
  let q = uni_queue
  let _ = datatype("unityping_typenv", "enum Unityping_typenv { Unityping_Mk(Ptree_tree[A], \{q}) }")
  let _ = def("unityping_te_typ", "(unityping_te_typ : (\{env}) -> Ptree_tree[A])(Unityping_Mk(m, q)) == m")
  let _ = def("unityping_te_equ", "(unityping_te_equ : (\{env}) -> \{q})(Unityping_Mk(m, q)) == q")
  let _ = def("unityping_initial", "(unityping_initial : \{env}) == Unityping_Mk(ptree_empty, NIL)")
  let _ = def("unityping_lookup",
    "∀ e : \{env}, ∀ x : Positive, unityping_lookup(e, x) == ptree_get(x, unityping_te_typ(e))")
  let _ = def("unityping_add",
    "∀ e : \{env}, ∀ x : Positive, ∀ t : A, unityping_add(e, x, t) == Unityping_Mk(ptree_set(x, t, unityping_te_typ(e)), unityping_te_equ(e))")
  let _ = def("unityping_defer",
    "∀ e : \{env}, ∀ x : Positive, ∀ y : Positive, unityping_defer(e, x, y) == Unityping_Mk(unityping_te_typ(e), CONS((x, y), unityping_te_equ(e)))")
  let _ = def("unityping_set", (
    $|∀ e : \{env}, ∀ x : Positive, ∀ t : A, unityping_set(e, x, t) ==
    #|  match unityping_lookup(e, x) {
    #|    NONE => OK(unityping_add(e, x, t));
    $|    SOME(u) => if t == u { OK(e) } else { Error([MSG(\{@lib.coq_string("bad definition/use of variable ")}), POS(x)]) }
    #|  }
  ))
  let arity = @lib.coq_string("arity mismatch")
  let list_rec = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))
  record("unityping_set_list", list_rec(tm((
    $|(unityping_set_list : (\{env}, List[Positive], List[A]) -> Res[\{env}])(e, NIL, ts) ==
    $|  (match ts { NIL => OK(e); CONS(t, tl) => Error(msg(\{arity})) }) &&
    #|unityping_set_list(e, CONS(x, xs), ts) ==
    $|  (match ts { NIL => Error(msg(\{arity}));
    $|    CONS(t, tl) => bind(unityping_set(e, x, t), (e1 : \{env}) => unityping_set_list(e1, xs, tl)) })
  ))), kind="definition")
  let _ = def("unityping_move", (
    $|∀ e : \{env}, ∀ x : Positive, ∀ y : Positive, unityping_move(e, x, y) ==
    #|  (if x == y { OK((F, e)) } else {
    #|    match (unityping_lookup(e, x), unityping_lookup(e, y)) {
    #|      (NONE, NONE) => OK((F, unityping_defer(e, x, y)));
    #|      (SOME(t), NONE) => OK((T, unityping_add(e, y, t)));
    #|      (NONE, SOME(u)) => OK((T, unityping_add(e, x, u)));
    #|      (SOME(t), SOME(u)) => if t == u { OK((F, e)) } else {
    $|        Error([MSG(\{@lib.coq_string("ill-typed move from ")}), POS(x), MSG(\{@lib.coq_string(" to ")}), POS(y)])
    #|      }
    #|    }
    #|  })
  ))
  record("unityping_solve_rec", list_rec(tm((
    $|(unityping_solve_rec : (\{env}, Bool, \{q}) -> Res[(\{env}, Bool)])(e, ch, NIL) == OK((e, ch)) &&
    #|unityping_solve_rec(e, ch, CONS(p, q)) ==
    $|  bind2(unityping_move(e, FST(p), SND(p)), (b : Bool) => (e1 : \{env}) => unityping_solve_rec(e1, ch || b, q))
  ))), kind="definition")
  let _ = def("unityping_weight_typenv", "∀ e : \{env}, unityping_weight_typenv(e) == LENGTH(unityping_te_equ(e))")
  let _ = def("unityping_round",
    "∀ e : \{env}, unityping_round(e) == unityping_solve_rec(Unityping_Mk(unityping_te_typ(e), NIL), F, unityping_te_equ(e))")
  // A round that changes the map consumes at least one queued equation.
  // The initial queue length therefore bounds the number of such rounds.
  record("unityping_solve_n", @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(tm((
    $|(unityping_solve_n : (Num, \{env}) -> Res[\{env}])(0, e) == OK(e) &&
    $|unityping_solve_n(SUC(n), e) == bind2(unityping_round(e), (e1 : \{env}) => (ch : Bool) =>
    #|  if ch { unityping_solve_n(n, e1) } else { OK(e) })
  ))), kind="definition")
  let _ = def("unityping_solve_constraints",
    "∀ e : \{env}, unityping_solve_constraints(e) == unityping_solve_n(unityping_weight_typenv(e), e)")
  let _ = def("unityping_makeassign", (
    $|∀ d : A, ∀ e : \{env}, ∀ x : Positive, unityping_makeassign(d, e, x) ==
    #|  match unityping_lookup(e, x) { NONE => d; SOME(t) => t }
  ))
  let _ = def("unityping_solve", (
    $|∀ d : A, ∀ e : \{env}, unityping_solve(d, e) ==
    $|  bind(unityping_solve_constraints(e), (e1 : \{env}) => OK(unityping_makeassign(d, e1)))
  ))
  let _ = def("unityping_agree", (
    $|∀ te : (Positive) -> A, ∀ q : \{q}, unityping_agree(te, q) ==
    #|  (∀ x : Positive, ∀ y : Positive, MEM((x, y), q) → te(x) == te(y))
  ))
  let _ = def("unityping_satisf", (
    $|∀ te : (Positive) -> A, ∀ e : \{env}, unityping_satisf(te, e) ==
    #|  ((∀ x : Positive, ∀ t : A, unityping_lookup(e, x) == SOME(t) → te(x) == t) &&
    #|   unityping_agree(te, unityping_te_equ(e)))
  ))
  let _ = def("unityping_accept", (
    $|∀ te : (Positive) -> A, ∀ r : Res[\{env}], unityping_accept(te, r) ==
    $|  (∃ e : \{env}, r == OK(e) && unityping_satisf(te, e))
  ))
}

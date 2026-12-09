// CompCert's lib/Lattice.v (v3.18), by Xavier Leroy and Andrew W. Appel.
// Copyright INRIA. Distributed under the LGPL, version 2.1 or later.
// SEMILATTICE and SEMILATTICE_WITH_TOP are predicates on operations.
// LBoolean.t is Bool and eqb is Boolean equality. The satisfaction
// theorems lboolean_semilattice and lboolean_semilattice_with_top package
// its laws. LPMap1, LPMap, LFSet, LFlat and LOption wait for the analyses.

///|
fn define_lattice() -> Unit raise {
  let ops = "∀ eq : (A, A) -> Bool, ∀ beq : (A, A) -> Bool, ∀ ge : (A, A) -> Bool, ∀ bot : A, ∀ lub : (A, A) -> A"
  let _ = def("semilattice",
    (
      $|\{ops}, semilattice(eq, beq, ge, bot, lub) ==
      $|  ((∀ x : A, eq(x, x)) &&
      $|   (∀ x : A, ∀ y : A, eq(x, y) → eq(y, x)) &&
      $|   (∀ x : A, ∀ y : A, ∀ z : A, eq(x, y) → eq(y, z) → eq(x, z)) &&
      $|   (∀ x : A, ∀ y : A, beq(x, y) == T → eq(x, y)) &&
      $|   (∀ x : A, ∀ y : A, eq(x, y) → ge(x, y)) &&
      $|   (∀ x : A, ∀ y : A, ∀ z : A, ge(x, y) → ge(y, z) → ge(x, z)) &&
      $|   (∀ x : A, ge(x, bot)) &&
      $|   (∀ x : A, ∀ y : A, ge(lub(x, y), x)) &&
      $|   (∀ x : A, ∀ y : A, ge(lub(x, y), y)))
    ))
  let _ = def("semilattice_with_top",
    "\{ops}, ∀ top : A, semilattice_with_top(eq, beq, ge, bot, lub, top) == (semilattice(eq, beq, ge, bot, lub) && (∀ x : A, ge(top, x)))")
  let _ = def("lboolean_eq", "∀ x : Bool, ∀ y : Bool, lboolean_eq(x, y) == (x == y)")
  let _ = def("lboolean_beq", "∀ x : Bool, ∀ y : Bool, lboolean_beq(x, y) == (x == y)")
  let _ = def("lboolean_ge", "∀ x : Bool, ∀ y : Bool, lboolean_ge(x, y) == (x == y || x == T)")
  let _ = def("lboolean_bot", "lboolean_bot == F")
  let _ = def("lboolean_top", "lboolean_top == T")
  let _ = def("lboolean_lub", "∀ x : Bool, ∀ y : Bool, lboolean_lub(x, y) == (x || y)")
}

///|
fn prove_lattice() -> Unit raise {
  let laws = [
    ("eq_refl", "∀ x : Bool, lboolean_eq(x, x)", ["x"]),
    ("eq_sym", "∀ x : Bool, ∀ y : Bool, lboolean_eq(x, y) → lboolean_eq(y, x)", ["x", "y"]),
    ("eq_trans", "∀ x : Bool, ∀ y : Bool, ∀ z : Bool, lboolean_eq(x, y) → lboolean_eq(y, z) → lboolean_eq(x, z)", ["x", "y", "z"]),
    ("beq_correct", "∀ x : Bool, ∀ y : Bool, lboolean_beq(x, y) == T → lboolean_eq(x, y)", ["x", "y"]),
    ("ge_refl", "∀ x : Bool, ∀ y : Bool, lboolean_eq(x, y) → lboolean_ge(x, y)", ["x", "y"]),
    ("ge_trans", "∀ x : Bool, ∀ y : Bool, ∀ z : Bool, lboolean_ge(x, y) → lboolean_ge(y, z) → lboolean_ge(x, z)", ["x", "y", "z"]),
    ("ge_bot", "∀ x : Bool, lboolean_ge(x, lboolean_bot)", ["x"]),
    ("ge_lub_left", "∀ x : Bool, ∀ y : Bool, lboolean_ge(lboolean_lub(x, y), x)", ["x", "y"]),
    ("ge_lub_right", "∀ x : Bool, ∀ y : Bool, lboolean_ge(lboolean_lub(x, y), y)", ["x", "y"]),
    ("ge_top", "∀ x : Bool, lboolean_ge(lboolean_top, x)", ["x"]),
  ]
  let equations = ["eq", "beq", "ge", "bot", "top", "lub"].map(n => thm("lboolean_" + n))
  for law in laws {
    let cases : Array[@tactics.Tactic] = [@tactics.repeat_tac(@tactics.gen_tac)]
    for v in law.2 {
      cases.push(@class.bool_cases_tac(tm("(\{v} : Bool)")))
    }
    let _ = lemma("lboolean_" + law.0, law.1, seq(cases + [rw(equations)]))
  }
  let ops = "lboolean_eq, lboolean_beq, lboolean_ge, lboolean_bot, lboolean_lub"
  let _ = lemma("lboolean_semilattice", "semilattice(\{ops})",
    rw([thm("semilattice")] + laws.map(law => thm("lboolean_" + law.0))))
  let _ = lemma("lboolean_semilattice_with_top", "semilattice_with_top(\{ops}, lboolean_top)",
    rw([thm("semilattice_with_top"), thm("lboolean_semilattice"), thm("lboolean_ge_top")]))
}

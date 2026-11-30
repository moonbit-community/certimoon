// CompCert's common/Memtype.v (v3.18): permissions and their order, and the
// kinds of permission.
//
// Differences from Coq:
// - The module type MEM is not ported: HOL has no module types. Memory.v
//   implements it and restates its definitions, so they are ported with
//   Memory (memory.mbt), where its axioms are theorems with the mem_
//   prefix (Mem.perm_implies becomes mem_perm_implies).
// - The hint database mem (Hint Constructors perm_order) is
//   perm_order_rules, given to MESON.

///|
fn define_memtype() -> Unit raise {
  let _ = datatype(
    "permission",
    "enum Permission { Freeable; Writable; Readable; Nonempty }",
  )
  let _ = inductive("perm_order", [("perm_order", "(Permission, Permission) -> Bool")], [
    "perm_order(p, p)",
    "perm_order(Freeable, p)",
    "perm_order(Writable, Readable)",
    "perm_order(p, Nonempty)",
  ])
  let _ = datatype("perm_kind", "enum Perm_kind { Max; Cur }")
}

///|
fn prove_memtype() -> Unit raise {
  let _ = lemma(
    "perm_order_trans",
    "∀ p1 : Permission, ∀ p2 : Permission, ∀ p3 : Permission, perm_order(p1, p2) && perm_order(p2, p3) → perm_order(p1, p3)",
    seq([rw([thm("perm_order_cases")]), meson([@ind_types.distinctness("permission")])]),
  )
}

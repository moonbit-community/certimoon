// CompCert's lib/BoolEqual.v (v3.18) is not ported, on purpose.
//
// It is Ltac machinery (bool_eq, bool_eq_refl, bool_eq_sound,
// decidable_equality_from) that generates boolean equality functions for
// Coq inductive types and proves them correct, so that Coq code can test
// equality of values such as operators and conditions. HOL's equality is
// already a function to bool, usable in definitions (`if x == y { ... }`),
// so ported definitions use it directly where CompCert calls a function
// that this machinery built. Its lemmas (proj_sumbool_is_true,
// false_not_true, proj_sumbool_true, dec_eq_from_bool_eq) are about Coq's
// sumbool and have no counterpart.

// Conditional checks run in package decl, for every package of the
// development at once (see tools/TLSF_CHECKS.md). These are the logic's
// names for its entry points.

///|
/// Whether a check session (package decl) is running.
pub fn checking_proof() -> Bool {
  @decl.active()
}

///|
/// Declare a lemma of the logic, or of a theory extending it, whose proof
/// runs lazily: `@decl.lemma` in the logic's registry.
#callsite(autofill(loc))
pub fn declare_proof(
  name : String,
  goal : @kernel.Term,
  proof : () -> @kernel.Thm raise,
  kind~ : String = "lemma",
  loc~ : SourceLoc,
) -> @kernel.Thm raise {
  @decl.lemma("logic", name, goal, proof, kind~, loc~)
}

///|
/// `prove`, keeping assumed premises during a check session: `@decl.prove`.
pub fn prove(goal : @kernel.Term, tac : @tactics.Tactic) -> @kernel.Thm raise {
  @decl.prove(goal, tac)
}

///|
/// `MATCH_MP_TAC`, for assumed polymorphic premises too: `@decl.match_mp_tac`.
pub fn match_mp_tac(th : @kernel.Thm) -> @tactics.Tactic raise {
  @decl.match_mp_tac(th)
}

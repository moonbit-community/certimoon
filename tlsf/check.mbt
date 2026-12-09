// Individual conditional checks of TLSF lemmas, through package decl: a
// session builds WasmCert, the core logic and TLSF with every lemma
// assumed, then runs one proof. See tools/TLSF_CHECKS.md.

///|
/// TLSF as a check session builds it: WasmCert and the core logic first
/// (`@logic.build`), then every TLSF declaration, raising rather than
/// aborting on a failure.
pub fn build() -> Unit raise {
  @logic.build()
  @theory.begin_theory("tlsf")
  defer @theory.end_theory()
  build_tlsf()
}

///|
/// Start a check session in a fresh process: every lemma of WasmCert, the
/// core logic and TLSF is assumed, and no proof runs. With `until`, stop
/// collecting at that lemma. Kernel definitions persist, so full replay
/// needs a separate process afterwards.
pub fn prepare_checks(until~ : String? = None) -> @decl.Plan raise {
  if loaded.val || @decl.started() {
    raise Failure("certimoon/tlsf: preparing checks requires a fresh process")
  }
  @decl.prepare([build], until~)
}

///|
/// Check one lemma (of TLSF, the core logic or WasmCert) assuming only the
/// statements before it. This conditional check is for development;
/// `verify` establishes the complete theory.
pub fn check_lemma(name : String) -> @decl.Check raise {
  prepare_checks(until=Some(name)).check(name)
}

///|
/// Full replay: execute every proof, require closed theorems, and audit
/// axioms. Returns the number of TLSF declarations.
pub fn verify() -> Int raise {
  if @decl.started() {
    raise Failure(
      "certimoon/tlsf: full replay requires a fresh process after conditional setup",
    )
  }
  @decl.prove_from_scratch()
  load()
  for name in names() {
    if !@kernel.hyp(thm(name)).is_empty() {
      raise Failure("certimoon/tlsf: full replay left hypotheses: " + name)
    }
  }
  @decl.require_no_trusted("certimoon/tlsf")
  @testkit.check_axioms()
  names().length()
}

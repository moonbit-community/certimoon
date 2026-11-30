// Replay dependencies before the backend declarations. A conditional
// session and a full kernel replay each require a fresh process.

///|
let loaded : Ref[Bool] = Ref::{ val: false }

///|
pub fn build() -> Unit raise {
  if loaded.val {
    return
  }
  loaded.val = true
  @common.build()
  @theory.begin_theory("CompCertBackend")
  define_registers()
  prove_registers()
}

///|
pub fn load() -> Unit {
  build() catch { e => abort(e.to_string()) }
}

///|
pub fn verify() -> Int raise {
  // common.verify audits lib and common, and rejects conditional sessions.
  let dependencies = @common.verify()
  build()
  for name, th in thms {
    if !@kernel.hyp(th).is_empty() {
      raise Failure("compcert/backend: full replay left hypotheses: " + name)
    }
  }
  @testkit.check_axioms()
  dependencies + thms.length()
}

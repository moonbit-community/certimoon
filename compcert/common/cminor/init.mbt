// Replay common before the Cminor declarations.

///|
let loaded : Ref[Bool] = Ref::{ val: false }

///|
pub fn build() -> Unit raise {
  if loaded.val {
    return
  }
  loaded.val = true
  @common.build()
  @theory.begin_theory("CompCertCminor")
  define_cminor_syntax()
  define_cminor_states()
  define_cminor_evaluation()
  define_cminor_control()
  define_cminor_step()
  define_cminor_semantics()
  prove_cminor_receptive()
  prove_cminor_evaluation()
  prove_cminor_determinate()
  define_cminor_outcome()
}

///|
pub fn load() -> Unit {
  build() catch { e => abort(e.to_string()) }
}

///|
pub fn verify() -> Int raise {
  let dependencies = @common.verify()
  build()
  for name, th in thms {
    if !@kernel.hyp(th).is_empty() {
      raise Failure("compcert/cminor: full replay left hypotheses: " + name)
    }
  }
  @decl.require_no_trusted("compcert/cminor")
  @testkit.check_axioms()
  dependencies + thms.length()
}

// Load common before the Cminor declarations.

///|
let loaded : Ref[Bool] = Ref::{ val: false }

///|
pub fn build() -> Unit raise {
  if loaded.val {
    return
  }
  loaded.val = true
  @common.build()
  port.load(interface_aliases, prove_package)
}

///|
fn prove_package() -> Unit raise {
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
  for entry in port.store.iter() {
    let (name, th) = entry
    if !@kernel.hyp(th).is_empty() {
      raise Failure("compcert/cminor: verification left hypotheses: " + name)
    }
  }
  @holi.require_no_trusted("compcert/cminor")
  @testkit.check_axioms()
  dependencies + port.store.len()
}

///|
/// Prove this package and check its interface and aliases in a fresh process.
pub fn check_interface() -> Unit raise {
  port.check(interface_aliases, load)
}

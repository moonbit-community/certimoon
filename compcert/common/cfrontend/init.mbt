// Replay Cminor before the C front-end declarations.

///|
let loaded : Ref[Bool] = Ref::{ val: false }

///|
pub fn build() -> Unit raise {
  if loaded.val {
    return
  }
  loaded.val = true
  @cminor.build()
  @theory.begin_theory("CompCertCfrontend")
  define_ctypes_syntax()
  define_ctypes_composite()
  define_ctypes_type_operations()
  prove_ctypes_type_operations()
  define_ctypes_layout()
  prove_ctypes_layout()
  define_ctypes_fields()
  define_ctypes_access()
  define_ctypes_ranks_and_signatures()
  define_ctypes_composite_env()
  define_ctypes_program()
}

///|
pub fn load() -> Unit {
  build() catch { e => abort(e.to_string()) }
}

///|
pub fn verify() -> Int raise {
  let dependencies = @cminor.verify()
  build()
  for name, th in thms {
    if !@kernel.hyp(th).is_empty() {
      raise Failure("compcert/cfrontend: full replay left hypotheses: " + name)
    }
  }
  @testkit.check_axioms()
  dependencies + thms.length()
}

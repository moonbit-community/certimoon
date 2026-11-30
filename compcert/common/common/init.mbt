// CompCert's common/, ported to HOL Light on top of lib/ (compcert/PLAN.md,
// phases 2 and 3): the definitions and lemmas, in the order of CompCert's
// dependencies.

///|
let loaded : Ref[Bool] = Ref::{ val: false }

///|
/// Load lib/ and then this port's definitions and lemmas (once).
pub fn load() -> Unit {
  if loaded.val {
    return
  }
  loaded.val = true
  build_common() catch {
    e => {
      println("compcert/common: " + e.to_string())
      abort(e.to_string())
    }
  }
}

///|
/// The port as a check session (package decl) builds it, once: like
/// `load`, but a failure is raised rather than aborting.
pub fn build() -> Unit raise {
  if loaded.val {
    return
  }
  loaded.val = true
  build_common()
}

///|
fn build_common() -> Unit raise {
  @lib.build()
  @theory.begin_theory("CompCertCommon")
  in_load.val = true
  defer {
    in_load.val = false
  }
  define_archi()
  prove_archi()
  define_ast()
  prove_ast()
  define_ast_programs()
  prove_ast_programs()
  define_ast_external()
  prove_ast_external()
  define_values()
  prove_values()
  define_values_lessdef()
  prove_values_lessdef()
  define_values_inject()
  prove_values_inject()
  define_memdata()
  define_memdata_decode_encode()
  prove_memdata()
}

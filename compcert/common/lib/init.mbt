// CompCert's lib/, ported to HOL Light: the definitions and lemmas, proved
// in the order of CompCert's dependencies.

///|
let loaded : Ref[Bool] = Ref::{ val: false }

///|
/// Load the port's definitions and lemmas (once).
pub fn load() -> Unit {
  if loaded.val {
    return
  }
  loaded.val = true
  @words.load()
  @theory.begin_theory("CompCertLib")
  in_load.val = true
  (fn() raise {
    define_positive()
    prove_positive()
    prove_positive_succ()
    define_coqlib_positive()
    define_coqlib_z()
    define_coqlib_lists()
    define_zbits()
    prove_zbits()
    define_integers()
    prove_integers()
    prove_integers_div_bits()
    prove_integers_testbit()
    prove_integers_ext()
    prove_integers_cmp()
    define_integers_int64()
    prove_integers_int64()
    define_maps_ptree()
    prove_maps_ptree()
  })() catch {
    e => {
      println("compcert/lib: " + e.to_string())
      abort(e.to_string())
    }
  }
  in_load.val = false
}

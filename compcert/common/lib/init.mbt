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
  build_lib() catch {
    e => {
      println("compcert/lib: " + e.to_string())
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
  build_lib()
}

///|
/// Full replay: load the port, require closed theorems, and audit axioms.
/// Returns the number of lemmas and definitions.
pub fn verify() -> Int raise {
  if @decl.started() {
    raise Failure(
      "compcert/lib: full replay requires a fresh process after a check session",
    )
  }
  @decl.prove_from_scratch()
  load()
  for name in names() {
    if !@kernel.hyp(thm(name)).is_empty() {
      raise Failure("compcert/lib: full replay left hypotheses: " + name)
    }
  }
  @decl.require_no_trusted("compcert/lib")
  @testkit.check_axioms()
  names().length()
}

///|
fn build_lib() -> Unit raise {
  @words.load()
  @permuted.load()
  port.load(interface_index, prove_package)
}

///|
fn prove_package() -> Unit raise {
  in_load.val = true
  defer {
    in_load.val = false
  }
  {
    define_positive()
    prove_positive()
    prove_positive_succ()
    define_coqlib_positive()
    define_coqlib_z()
    define_coqlib_lists()
    define_coqlib_is_tail()
    define_zbits()
    prove_zbits()
    define_integers()
    prove_integers()
    prove_integers_div_bits()
    prove_integers_testbit()
    prove_integers_ext()
    prove_integers_bitfield()
    prove_integers_bitfield_insert()
    prove_integers_cmp()
    define_integers_int64()
    prove_integers_int64()
    define_maps_ptree()
    prove_maps_ptree()
    define_pset()
    prove_pset()
    define_maps_ptree_map()
    prove_maps_ptree_map()
    prove_maps_elements()
    prove_maps_extensionality()
    define_pset_operations()
    prove_pset_membership()
    define_maps_pmap()
    prove_maps_pmap()
    define_maps_imap()
    prove_maps_imap()
    define_maps_zmap()
    prove_maps_zmap()
    define_maps_emap()
    prove_maps_emap()
    define_maps_ptree_of_list()
    prove_maps_ptree_of_list()
    prove_maps_ptree_related()
    define_errors()
    prove_errors()
    define_iteration()
    prove_iteration()
    define_postorder_sort()
    prove_postorder_sort_permutation()
    prove_postorder_sort()
    define_postorder()
    prove_postorder_decreases()
    prove_postorder_correct()
    define_intv()
    prove_intv()
    define_lattice()
    prove_lattice()
    define_heaps_raw()
    prove_heaps_partition()
    prove_heaps_extrema()
    define_heaps()
    prove_heaps()
    define_unionfind_base()
    prove_unionfind_base()
    define_unionfind_updates()
    prove_unionfind_update_wf()
    prove_unionfind_union()
    prove_unionfind_paths()
    prove_unionfind_find()
    prove_unionfind_lookup_updates()
    prove_unionfind_lookup_equations()
    define_unionfind_signature()
    define_unionfind_ptree()
    prove_unionfind_ptree()
    prove_unionfind_ptree_signature()
    define_floats()
    prove_floats()
  }
}

///|
/// Prove this package and check its interface and index in a fresh process.
pub fn check_interface() -> Unit raise {
  port.check(interface_index, load)
}

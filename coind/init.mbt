// The tool's examples, loaded once on demand: what `thm` and `listing`
// show. A package that only defines relations with
// new_coinductive_definition does not load them (they define the
// constants forever, even_inf and odd_inf).

///|
let loaded : Ref[Bool] = Ref::{ val: false, }

///|
/// Whether load() is running: the theorems it records are the listing.
let in_load : Ref[Bool] = Ref::{ val: false, }

///|
/// Define and prove the examples (once).
pub fn load() -> Unit {
  if loaded.val {
    return
  }
  loaded.val = true
  build_coind() catch {
    e => {
      let msg = match e {
        Failure(m) => m
        _ => e.to_string()
      }
      println("certimoon/coind: loading failed: " + msg)
      abort("certimoon/coind: loading failed: " + msg)
    }
  }
}

///|
fn build_coind() -> Unit raise {
  if @theory.fast_load.val &&
    store.try_fast_load(() => restore_meta(interface_meta)) {
    return
  }
  store.mark_proof_start()
  @theory.begin_theory("Coinduction")
  in_load.val = true
  {
    defer {
      in_load.val = false
      @theory.end_theory()
    }
    section("Infinite sequences of steps (examples.mbt)")
    prove_forever()
    section("Mutual coinduction: alternating steps (examples.mbt)")
    prove_alternating()
  }
  store.mark_proof_end()
  if @theory.fast_load.val &&
    @theory.lookup_interface("Coinduction") is Some(expected) {
    interface_matches.val = Some(store.export_interface() == expected)
  }
}

///|
/// Prove this package and check its interface and metadata in a fresh process.
pub fn check_interface() -> Unit raise {
  let name = store.theory()
  if @kernel.trusted_theories().any(t => t == name) {
    raise Failure(name + ": checking an interface requires a fresh process")
  }
  @theory.force_prove(name)
  load()
  let matches = match interface_matches.val {
    Some(result) => result
    None => @theory.lookup_interface(name) == Some(store.export_interface())
  }
  if !matches || export_meta() != interface_meta {
    raise Failure(
      name + " interface is out of date. Run python3 tools/gen_interface.py coind",
    )
  }
}

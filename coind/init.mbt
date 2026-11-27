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
  @theory.begin_theory("Coinduction")
  in_load.val = true
  (fn() raise {
    section("Infinite sequences of steps (examples.mbt)")
    prove_forever()
    section("Mutual coinduction: alternating steps (examples.mbt)")
    prove_alternating()
  })() catch {
    e => {
      let msg = match e {
        Failure(m) => m
        _ => e.to_string()
      }
      println("certimoon/coind: loading failed: " + msg)
      abort("certimoon/coind: loading failed: " + msg)
    }
  }
  in_load.val = false
  @theory.end_theory()
}

// RFC 1950 framing specifications and total-correctness proofs for the
// `#hol.wat` source inline-WAT kernels in `zlib.wasm/internal/zlib_kernel/`.

///|
using @logic {
  thm,
  section,
  seq,
  ths,
}

///|
using @proofutil {
  rw,
  arw,
  asimp,
  both,
  calc,
  gen,
  strip,
  take_star,
  val_words_tac,
  star_rules,
}

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None, }

///|
pub fn load() -> Unit raise {
  if theory.val is Some(_) {
    return
  }
  @compressspec.load()
  theory.val = Some(
    @logic.extend_theory("zlibproof", build, title="RFC 1950 Zlib Framing"),
  )
}

///|
fn build() -> Unit raise {
  build_framing()
  prove_source()
}

///|
pub fn names() -> Array[String] raise {
  load()
  theory.val.unwrap().names()
}

///|
pub fn listing() -> String raise {
  load()
  theory.val.unwrap().listing()
}

///|
pub fn listing_json() -> String raise {
  load()
  theory.val.unwrap().listing_json()
}

///|
pub fn dependencies() -> String raise {
  load()
  theory.val.unwrap().dependencies()
}

///|
/// Replay the complete transitive proof in a fresh process.
/// Returns the declaration count and the number of axioms added after
/// loading HOL Light's word library. Both axiom sets are audited.
pub fn verify() -> (Int32, Int32) raise {
  let report = @logic.verify_release("zlibproof", load, release_roots)
  (report.declarations, report.axioms)
}

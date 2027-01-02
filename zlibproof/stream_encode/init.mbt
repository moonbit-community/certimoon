///|
using @logic {thm, seq, ths, section}

///|
using @proofutil {rw, arw, zeros_tac}

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None }

///|
pub fn load() -> Unit raise {
  if theory.val is Some(_) {
    return
  }
  @compressspec.load()
  theory.val = Some(
    @logic.extend_theory(
      "streamencodeproof",
      build,
      title="Incremental DEFLATE encoder",
    ),
  )
}

///|
fn build() -> Unit raise {
  section("Inline WAT memory kernels total correctness")
  prove_sources()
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

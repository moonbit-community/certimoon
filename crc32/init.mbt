// A table-driven CRC-32 in WebAssembly, verified against the bitwise
// definition of the checksum, on top of the general Wasm logic.

///|
let loaded : Ref[Bool] = Ref::{ val: false, }

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None, }

///|
/// Replay the CRC-32 proofs once; the core logic loads first.
pub fn load() -> Unit {
  if @decl.started() {
    abort(
      "certimoon/crc32: full replay requires a fresh process after conditional setup",
    )
  }
  if loaded.val {
    return
  }
  loaded.val = true
  theory.val = Some(
    @logic.extend_theory("crc32", fn() raise { build_crc32() }, title="CRC-32") catch {
      e => {
        let message = "certimoon/crc32: " + e.to_string()
        println(message)
        abort(message)
      }
    },
  )
}

///|
fn build_crc32() -> Unit raise {
  section("The CRC-32 checksum, bit by bit (spec.mbt)")
  prove_crc_spec()
  section("Four bytes at a time, by tables (spec.mbt)")
  prove_crc_tables()
  prove_crc_words()
  section("Loads from the tables and the input (rules.mbt)")
  prove_crc_rules()
  section("What the loop's conditions need (vcs.mbt)")
  prove_crc_vc_facts()
  section("The compiled loop (code.mbt)")
  prove_crc32_code()
}

///|
/// CRC-32 as a check session builds it: WasmCert and the core logic, then
/// every CRC-32 declaration.
pub fn build() -> Unit raise {
  @logic.build()
  @theory.begin_theory("crc32")
  defer @theory.end_theory()
  build_crc32()
}

///|
/// Full replay: every proof runs, every theorem must be closed, and no axiom
/// may be added. Returns the number of CRC-32 declarations.
pub fn verify() -> Int raise {
  if @decl.started() {
    raise Failure(
      "certimoon/crc32: full replay requires a fresh process after conditional setup",
    )
  }
  @decl.prove_from_scratch()
  load()
  for name in names() {
    if !@kernel.hyp(thm(name)).is_empty() {
      raise Failure("certimoon/crc32: full replay left hypotheses: " + name)
    }
  }
  @decl.require_no_trusted("certimoon/crc32")
  @testkit.check_axioms()
  names().length()
}

///|
fn extension() -> @logic.Extension {
  load()
  theory.val.unwrap()
}

///|
/// A CRC-32 theorem, or a theorem of the underlying logic.
pub fn thm(name : String) -> @kernel.Thm {
  if @logic.checking_proof() {
    return @logic.thm(name)
  }
  load()
  @logic.thm(name)
}

///|
/// The names registered by the CRC-32 proofs, excluding the core theory.
pub fn names() -> Array[String] {
  extension().names()
}

///|
pub fn listing() -> String raise {
  extension().listing()
}

///|
pub fn listing_json() -> String raise {
  extension().listing_json()
}

///|
pub fn dependencies() -> String raise {
  extension().dependencies()
}

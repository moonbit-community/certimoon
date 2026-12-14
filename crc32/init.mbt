// A table-driven CRC-32 in WebAssembly, verified against the bitwise
// definition of the checksum, on top of the general Wasm logic.

///|
let loaded : Ref[Bool] = Ref::{ val: false, }

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None, }

///|
/// Prove the CRC-32 theory once; the core logic loads first.
pub fn load() -> Unit {
  if loaded.val {
    return
  }
  loaded.val = true
  theory.val = Some(
    @logic.extend_theory(
      "crc32",
      fn() raise { build_crc32() },
      title="CRC-32",
      meta=interface_meta,
    ) catch {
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
/// Full verification, in a fresh process: no theory is fast-loaded from
/// its `.holi` interface, every proof runs, every theorem must be closed,
/// and no axiom may be added. Returns the number of CRC-32 declarations.
pub fn verify() -> Int raise {
  @theory.fast_load.val = false
  load()
  for name in names() {
    if !@kernel.hyp(thm(name)).is_empty() {
      raise Failure("certimoon/crc32: verification left hypotheses: " + name)
    }
  }
  let trusted = @kernel.trusted_theories()
  if !trusted.is_empty() {
    raise Failure(
      "certimoon/crc32: fast-loaded theory interfaces: " +
      [for name in trusted => name].join(", "),
    )
  }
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

///|
/// Prove this package and check its interface and metadata in a fresh process.
pub fn check_interface() -> Unit raise {
  if @kernel.trusted_theories().any(t => t == "crc32") {
    raise Failure("crc32: checking an interface requires a fresh process")
  }
  @theory.force_prove("crc32")
  extension().check_interface(interface_meta)
}

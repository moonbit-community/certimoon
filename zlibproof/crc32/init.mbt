// Slice-by-8 and 4-way striped IEEE CRC-32 algebra and total-correctness proofs
// for the `#hol.wat` source inline-WAT kernels in `zlib.wasm/raw/crc32/`.

///|
using @logic {
  heap,
  hprop,
  sassn,
  solve,
  subst_vars,
  thm,
  def,
  lemma,
  section,
  seq,
  ths,
  tm,
  have,
  arith,
}

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None }

///|
pub fn load() -> Unit raise {
  if theory.val is Some(_) {
    return
  }
  @compressspec.load()
  theory.val = Some(
    @logic.extend_theory("crc32proof", build, title="Slice-by-8 IEEE CRC-32"),
  )
}

///|
fn build() -> Unit raise {
  section("Bit-linearity and load rules (base.mbt)")
  prove_crc_base()
  prove_crc_load_rules()
  section("Eight reflected slices and public streaming (algebra.mbt)")
  algebra()
  prefix_rules()
  cursor_rules()
  lookup_rules()
  section("Ranked loops and block/branch wrappers (loops.mbt)")
  rank_safety()
  section("Inline WAT CRC-32 total correctness (source.mbt)")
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
using @proofutil {
  rw,
  arw,
  at,
  bs,
  gen,
  strip,
  calc,
  asimp,
  both,
  exs,
  val_words_tac,
  take_star,
  values,
  region,
  star_rules,
  beta,
  split_loop,
  zeros_tac,
}

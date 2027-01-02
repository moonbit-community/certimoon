///|
using @logic {
  def_q,
  prim_q,
  lemma_q,
  thm,
  seq,
  ths,
  solve,
  subst_vars,
  section,
}

///|
using @proofutil {
  star_rules,
  gen,
  strip,
  calc,
  arw,
  rw,
  asimp,
  both,
  val_words_tac,
  take_star,
  split_loop,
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
    @logic.extend_theory("gzipproof", build, title="RFC 1952 gzip"),
  )
}

///|
fn build() -> Unit raise {
  section("RFC 1952 framing status encodings and word bridges")
  header_rules()
  source_rules()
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

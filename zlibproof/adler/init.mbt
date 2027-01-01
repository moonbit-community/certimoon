// Seeded SIMD Adler-32 proofs for the source and extracted instructions.
// Consumers instantiate the generic triple and reduction bound to their own
// module specification table and check code equality in the HOL kernel.

///|
using @logic {
  solve,
  subst_vars,
  thm,
  def_q,
  def_term,
  prim_q,
  lemma_q,
  lemma_term,
  section,
  seq,
  ths,
  have_q,
  arith_q,
}

///|
using @kernel {type Term}

///|
using @quote {q, qty, elab_term, elab_type, mp_at}

///|
using @basics {mk_eq}

///|
using @bool {mk_imp}

///|
using @proofutil {
  frame,
  values,
  star_rules,
  rw,
  arw,
  at_q,
  at_term,
  gen,
  strip,
  calc,
  asimp,
  both,
  exs_q,
  exs_term,
  have_tm,
  val_words_tac,
  beta,
  split_loop,
  app,
  nat,
  word32,
  i32_term,
  v128_term,
  value_list,
  values_term,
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
    @logic.extend_theory("adlerproof", build, title="Seeded SIMD Adler-32"),
  )
}

///|
fn build() -> Unit raise {
  section("Word arithmetic and ranked loop safety")
  adler_machine_rules()
  adler_rank_safety()
  section("Deferred Adler-32 cursor and row folding")
  prove_adler_math()
  prove_adler_cursor()
  adler_rows()
  section("SIMD lane algebra and accumulator projection")
  adler_lanes()
  adler_dots()
  adler_accumulators()
  section("Extracted SIMD Adler-32 update loops")
  share_update(
    prove_update_loops(Extracted, @wasm.code_of_wat(adler_update_wat)),
  )
  section("Inline WAT Adler-32 total correctness")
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

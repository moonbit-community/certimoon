// Shared seeded SIMD Adler-32 theory and extracted instruction-list proof.
// Consumers instantiate the generic triple and reduction bound to their own
// module specification table and check code equality in the HOL kernel.

///|
using @logic {
  body_post,
  body_pre,
  heap,
  rty,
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
using @proofutil {
  bs,
  frame,
  i32,
  v128,
  hol_list,
  values,
  star_rules,
  rw,
  arw,
  at,
  specialize,
  gen,
  strip,
  calc,
  asimp,
  both,
  exs,
  have_tm,
  val_words_tac,
  beta,
  split_loop,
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
  share_update(prove_update_loops())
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
let module_vars : String = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "

///|
#callsite(autofill(loc))
fn prim(
  name : String,
  eqs : String,
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  let th = @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(
    tm(eqs),
  ) catch {
    e => raise Failure("defining " + name + ": " + e.to_string())
  }
  @logic.record(name, th, kind="definition", doc~, loc~)
}

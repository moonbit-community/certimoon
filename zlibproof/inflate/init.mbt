// RFC 1951 raw DEFLATE proof rules and total-correctness proofs for the
// `#hol.wat` source inline-WAT kernels in `zlib.wasm/raw/inflate/`.

///|
using @logic {
  arith,
  def,
  have,
  heap,
  hprop,
  lemma,
  rty,
  sassn,
  section,
  seq,
  solve,
  subst_vars,
  thm,
  ths,
  tm,
  w32,
}

///|
using @proofutil {
  arw,
  as_word,
  asimp,
  at,
  beta,
  both,
  bs,
  calc,
  cell,
  exs,
  frame,
  gen,
  hol_list,
  i32,
  ns,
  region,
  rw,
  specialize,
  split_loop,
  star_rules,
  stars,
  strip,
  take_star,
  val_words_tac,
  values,
  zero,
}

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None, }

///|
pub fn load() -> Unit raise {
  if theory.val is Some(_) {
    return
  }
  @compressspec.load()
  ignore(shared())
  theory.val = Some(
    @logic.extend_theory("inflateproof", build, title="Raw DEFLATE"),
  )
}

///|
fn build() -> Unit raise {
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
/// Define by primitive recursion only. Keep the original equations for
/// rewriting and the review listing, including constructor case splits.
#callsite(autofill(loc))
fn prim(
  name : String,
  eqs : String,
  on~ : String = "num",
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  let recursion = match on {
    "num" => @nums.thm("num_RECURSION")
    "list" => @ind_types.thm("list_RECURSION")
    "option" => @ind_types.thm("option_RECURSION")
    _ => @logic.thm(on + "_recursion")
  }
  let th = @recursion.new_recursive_definition(recursion)(tm(eqs)) catch {
    e => raise Failure("defining " + name + ": " + e.to_string())
  }
  @logic.record(name, th, kind="definition", doc~, loc~)
}

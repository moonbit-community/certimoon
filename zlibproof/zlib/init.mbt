// The RFC 1950 and 1951 definitions are independent of the machine.
// The binary refinement below relates their results to the release export.

///|
using @logic {
  subst_vars,
  heap,
  hprop,
  rty,
  solve,
  sym_prove,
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
using @adlerproof {
  adler_mem,
  adler_limits,
}

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None, }

///|
pub fn load() -> Unit raise {
  if theory.val is Some(_) {
    return
  }
  @compressspec.load()
  @adlerproof.load()
  ignore(@inflateproof.shared())
  theory.val = Some(
    @logic.extend_theory("zlibproof", build, title="Zlib and DEFLATE"),
  )
}

///|
fn build() -> Unit raise {
  build_binary()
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

///|
using @proofutil {
  bs,
  rw,
  arw,
  at,
  strip,
  gen,
  calc,
  asimp,
  both,
  exs,
  take_star,
  val_words_tac,
  i32,
  hol_list,
  values,
  as_word,
  stars,
  cell,
  frame,
  region,
  star_rules,
  specialize,
}

///|
using @inflateproof {
  natives,call_rules,
  type FunctionSpec,
  type Fragment,
  abi_vars,
  raw_spec,
  length_spec,
  public_spec,
  function_spec,
  memory,
  original,
  reg_vars,
  limits,
  source,
  input_vars,
  sub_test,
  headers,
  cursor_mem,
  close_cursor,
  raw_memory,
  dict_frame,dict_vars,dict_limits,dict_headers,seed_limits,
  get_fact,segment,bounded_call,prepend_bounds,
  raw_sign,
  define_specs,
  programs,
  prove_leaf,
  prove_module,
  prove_export,
  prove_call,
  module_bounds,
  prove_closed,
  prove_raw,
  length_calls,
  state_lambda,
}

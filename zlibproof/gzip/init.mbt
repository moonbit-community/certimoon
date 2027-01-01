///|
using @logic { def, lemma, thm, seq, ths, tm, solve, have, arith, sym_prove,
  heap, hprop, rty, sassn, body_post, body_pre, section }

///|
using @proofutil {
  values, hol_list, i32, as_word, bs, frame, region, stars, cell, star_rules,
  gen, strip, calc, arw, rw, asimp, both, exs, at, specialize, val_words_tac,
  take_star, split_loop,
}

///|
using @inflateproof {
  type FunctionSpec, type Fragment, function_spec, typed,
  source, mem_type, get_fact, sub_test, state_lambda, fragment,
}

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None }

///|
pub fn load() -> Unit raise {
  if theory.val is Some(_) { return }
  @compressspec.load()
  @crc32proof.load()
  ignore(@inflateproof.shared())
  theory.val = Some(@logic.extend_theory("gzipproof", build, title="RFC 1952 gzip"))
}

///|
fn build() -> Unit raise {
  check_closure()
  section("RFC 1952 framing, checksums and raw decoder refinement")
  header_rules()
  trailer_rules()
  scratch_rules()
  member_rules()
  range_rules()
  section("Member progress and concatenated output")
  walk_rules()
  path_rules()
  term_rules()
  let funcs = functions()
  let bodies = @inflateproof.programs(funcs,gzip_manifest.functions.map(f=>f.wat))
  placement()
  let exports = ["inflate_member","inflate"].map(name=>funcs[role(name).ordinal])
  let proofs = exports.map(f=>adequacy(funcs,f))
  section("Native bodies and direct calls")
  let specs = @inflateproof.define_specs(funcs)
  let table = link_module(funcs,specs,bodies)
  section("Whole-memory refinement and totality")
  for k,f in exports {
    let call = @inflateproof.prove_call(funcs,table,specs[f.ordinal],name=f.name)
    close_export(f,proofs[k],call)
  }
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

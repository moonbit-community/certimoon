// The RFC 1950 and 1951 definitions are independent of the machine.
// The binary refinement below relates their results to the release export.

///|
using @logic {
  body_post,
  body_pre,
  call_post,
  call_pre,
  fprop,
  heap,
  hprop,
  program,
  rty,
  sassn,
  solve,
  subst_vars,
  sym_prove,
  thm,
  w32,
  w8,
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
let theory : Ref[@logic.Extension?] = Ref::{ val: None, }

///|
pub fn load() -> Unit raise {
  if theory.val is Some(_) {
    return
  }
  theory.val = Some(
    @logic.extend_theory("zlibproof", build, title="Zlib and DEFLATE"),
  )
}

///|
fn build() -> Unit raise {
  section("Bit positions and little-endian fields (spec_bits.mbt)")
  define_bits()
  section("Canonical Huffman trees (spec_huffman.mbt)")
  define_huffman()
  section("RFC 1951 tables and arithmetic equivalents (spec_deflate.mbt)")
  define_tables()
  section("Reversed output and overlapping matches (spec_copy.mbt)")
  define_copy()
  section("Fixed and dynamic alphabets (spec_deflate.mbt)")
  define_dynamic()
  section("DEFLATE commands and bounded traversal (spec_deflate.mbt)")
  define_commands()
  define_walk()
  section("Adler-32 (spec_adler.mbt)")
  define_adler()
  section("RFC 1950 framing (spec_zlib.mbt)")
  define_zlib()
  section("Progress and termination (progress.mbt)")
  prove_progress()
  section("Capacity and overflow witnesses (capacity.mbt)")
  define_witness()
  prove_walk_capacity()
  prove_member_capacity()
  build_binary()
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
fn rw(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.rewrite_tac(ths(ts))
}

///|
fn arw(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_rewrite_tac(ths(ts))
}

///|
fn at(name : String, args : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args.map(tm)), @logic.thm(name))
}

///|
let bs : String = "List[Word[8]]"

///|
let ns : String = "List[Num]"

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

///|
/// Replay the complete transitive proof in a fresh process.
/// Returns the declaration count and the number of axioms added after
/// loading HOL Light's word library. Both axiom sets are audited.
pub fn verify() -> (Int32, Int32) raise {
  @theory.fast_load.val = false
  @words.load()
  @testkit.check_axioms()
  let foundations = @kernel.axioms().length()
  load()
  let declarations = names()
  if !declarations.contains("zlib_inflate_total") {
    raise Failure("missing zlib_inflate_total")
  }
  for name in declarations {
    if !@kernel.hyp(thm(name)).is_empty() {
      raise Failure("open hypotheses in " + name)
    }
  }
  if !@kernel.trusted_theories().is_empty() {
    raise Failure("unexpected fast-loaded theories")
  }
  @testkit.check_axioms()
  let added = @kernel.axioms().length() - foundations
  if added != 0 {
    raise Failure("unexpected axioms added during CertiMoon replay")
  }
  (declarations.length(), added)
}

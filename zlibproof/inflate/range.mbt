// The gzip closure retains both offsets and specializes the window.
// After the address addition local 3 is the destination of this member.
// Local 4 is dead. The enclosing dispatcher owns all length headers.

///|
fn ranged_leaf() -> Bool {
  active_leaf.val is Some({ ranged: true, .. })
}

///|
fn leaf_headers() -> Array[String] {
  if ranged_leaf() || source_leaf() { ["emp"] } else { headers() }
}

///|
let range_setup = "origin <= LENGTH(input) && win == 32768 && word_add((base : Word[32]),(shift : Word[32])) == dst"

///|
let source_setup = "origin <= LENGTH(input) && win <= 32768 && word_add((base : Word[32]),(shift : Word[32])) == dst"

///|
fn range_params(initial : Bool) -> Array[String] {
  ["src", "word((origin : Num))", reg_vars[1],
   if initial { "base" } else { "dst" }, if initial { "shift" } else { "" },
   reg_vars[3], "dp", "word(LENGTH((seed : List[Word[8]])))", "work", "nw"]
}

///|
fn source_params(initial : Bool) -> Array[String] {
  ["src", "word((origin : Num))", reg_vars[1],
   if initial { "base" } else { "dst" }, if initial { "shift" } else { "" },
   reg_vars[3], "dp", "word(LENGTH((seed : List[Word[8]])))",
   "word((win : Num))", "work", "nw"]
}

///|
/// Header-free raw contract over the remaining destination, with an arbitrary
/// caller frame (including any already produced prefix).
pub fn range_spec() -> FunctionSpec {
  let f = raw_spec(true)
  let body = (s : String) => s.replace_all(old=headers()[0], new="emp")
  let setup = seed_limits + " && " + range_setup
  let before = body(memory(original,seed_frame))
  function_spec(
    "raw", f.vars + ["base", "shift"], range_params(true), 21, before,
    member_result, body(raw_memory(res,fr=seed_frame)),
    requires="(zfact : Bool) && \{limits} && \{setup}", ensures=post_facts,
  )
}

// PTree (maps.mbt), extracted to MoonBit and run. The extraction is
// __snapshot__/ptree.mbt; the package `ptree` (compcert/common/ptree)
// compiles it through a link. Extracted CompCert code is a derivative of
// CompCert, so it stays in this LGPL module, not in certimoon's extract/.
//
// Names: PTree.x is x, and a prime becomes 1 (get' is get1, tree' Tree1).

///|
/// The extraction, and `compute` with PTree's equations.
priv struct Ptree {
  ext : @extract.Extraction
  eval : (@kernel.Term) -> @kernel.Thm raise
}

///|
let ptree_state : Ref[Ptree?] = Ref::{ val: None }

///|
let ptree_defs : Array[String] = [
  "ptree_node", "ptree_empty", "ptree_get'", "ptree_get", "ptree_set0", "ptree_set'",
  "ptree_set", "ptree_rem'", "ptree_remove",
]

///|
fn ptree_hol() -> Ptree raise {
  if ptree_state.val is Some(h) {
    return h
  }
  @lib.load() // defines the datatypes
  let ext = @extract.Extraction::new()
  for ty in [("positive", "Positive"), ("ptree_tree'", "Tree1"), ("ptree_tree", "Tree")] {
    ext.add_datatype(ty.0)
    ext.rename_type(ty.0, ty.1)
  }
  let defs = ptree_defs.map(@lib.thm)
  for i, d in defs {
    ext.add_definition(d)
    ext.rename(ptree_defs[i], ptree_defs[i].replace(old="ptree_", new="").replace(old="'", new="1"))
  }
  let cs = @compute.bool_compset(())
  @compute.add_thms(@list.List(defs), cs)
  let h : Ptree = { ext, eval: @compute.cbv_conv(cs) }
  ptree_state.val = Some(h)
  h
}

///|
test "extract PTree" (t : @test.Test) {
  t.write(ptree_hol().ext.to_moonbit())
  t.snapshot(filename="ptree.mbt")
}

///|
test "extract positive sets over PTree and Unit" {
  @lib.load()
  let ext = @extract.Extraction::new()
  // Use the same representation of HOL's unit as Renumber extraction.
  for ty in ["positive", "1", "ptree_tree'", "ptree_tree"] {
    ext.add_datatype(ty)
  }
  ext.rename_type("1", "CoqUnit")
  for name in ptree_defs + ["pset_empty", "pset_add", "pset_mem", "pset_in"] {
    ext.add_definition(@lib.thm(name))
  }
  let source = ext.to_moonbit()
  assert_true(source.contains("pub fn pset_empty"))
  assert_true(source.contains("pub fn pset_add"))
  assert_true(source.contains("pub fn pset_mem"))
  assert_true(source.contains("pub fn pset_in"))
  assert_true(source.contains("[CoqUnit]"))
  assert_true(source.contains("ptree_set(x, K__one, s)"))
}

///|
/// `n` (≥ 1) as a positive: its binary digits after the leading 1, least
/// significant outermost, as in Coq.
fn pos_of(n : Int) -> @ptree.Positive {
  if n == 1 {
    XH
  } else if n % 2 == 0 {
    XO(pos_of(n / 2))
  } else {
    XI(pos_of(n / 2))
  }
}

///|
fn pos_s(p : @ptree.Positive) -> String {
  match p {
    XH => "XH"
    XO(q) => "XO(" + pos_s(q) + ")"
    XI(q) => "XI(" + pos_s(q) + ")"
  }
}

///|
fn tree1_s(t : @ptree.Tree1[Int]) -> String {
  match t {
    Node001(r) => "Node001(\{tree1_s(r)})"
    Node010(x) => "Node010(\{x})"
    Node011(x, r) => "Node011(\{x}, \{tree1_s(r)})"
    Node100(l) => "Node100(\{tree1_s(l)})"
    Node101(l, r) => "Node101(\{tree1_s(l)}, \{tree1_s(r)})"
    Node110(l, x) => "Node110(\{tree1_s(l)}, \{x})"
    Node111(l, x, r) => "Node111(\{tree1_s(l)}, \{x}, \{tree1_s(r)})"
  }
}

///|
/// A tree as a HOL term, in the term syntax.
fn tree_s(t : @ptree.Tree[Int]) -> String {
  match t {
    Empty => "(Empty : Ptree_tree[Num])"
    Nodes(m) => "Nodes(\{tree1_s(m)})"
  }
}

///|
fn opt_s(o : Int?) -> String {
  match o {
    None => "(NONE : Option[Num])"
    Some(x) => "SOME(\{x})"
  }
}

///|
/// Checks that `compute` takes `call` to `expected`.
fn ptree_check(call : String, expected : String) -> Unit raise {
  let th = (ptree_hol().eval)(@lib.tm(call))
  let (l, got) = @kernel.dest_eq(@kernel.concl(th))
  if !@basics.aconv(l, @lib.tm(call)) {
    raise Failure("compute evaluated something else: " + call)
  }
  if !@basics.aconv(got, @lib.tm(expected)) {
    raise Failure(
      call + "\n  compute: " + @term_syntax.print_term(got) + "\n  moonbit: " + expected,
    )
  }
}

///|
/// A small linear congruential generator, so the test is deterministic.
priv struct Rng {
  mut s : Int
}

///|
fn Rng::below(self : Rng, n : Int) -> Int {
  self.s = (self.s * 1103515245 + 12345) & 0x7fffffff
  (self.s >> 8) % n
}

///|
test "extracted PTree agrees with compute" {
  // trees of up to 6 keys in 1..15 (depth 4), grown by random set and
  // remove; each step checks the operation, and get on 3 keys, against
  // compute on the same call with the tree written out
  let rng = Rng::{ s: 2026 }
  let mut checks = 0
  for _ in 0..<12 {
    let mut t : @ptree.Tree[Int] = @ptree.empty()
    for _ in 0..<6 {
      let k = pos_of(rng.below(15) + 1)
      let next = if rng.below(3) == 0 {
        ptree_check("ptree_remove(\{pos_s(k)}, \{tree_s(t)})", tree_s(@ptree.remove(k, t)))
        @ptree.remove(k, t)
      } else {
        let v = rng.below(4)
        ptree_check("ptree_set(\{pos_s(k)}, \{v}, \{tree_s(t)})", tree_s(@ptree.set(k, v, t)))
        @ptree.set(k, v, t)
      }
      checks += 1
      t = next
      for _ in 0..<3 {
        let i = pos_of(rng.below(15) + 1)
        ptree_check("ptree_get(\{pos_s(i)}, \{tree_s(t)})", opt_s(@ptree.get(i, t)))
        checks += 1
      }
    }
  }
  ptree_check("(ptree_empty : Ptree_tree[Num])", tree_s(@ptree.empty()))
  inspect(checks + 1, content="289")
}

///|
test "extracted PTree behaves as a finite map" {
  // gsspec and grspec: against an association list, on random operations
  // over keys 1..200; removing every key gives back Empty, so the trees stay
  // canonical
  let rng = Rng::{ s: 7 }
  for _ in 0..<50 {
    let mut t : @ptree.Tree[Int] = @ptree.empty()
    let model : Map[Int, Int] = Map([])
    for _ in 0..<100 {
      let n = rng.below(200) + 1
      if rng.below(3) == 0 {
        t = @ptree.remove(pos_of(n), t)
        model.remove(n)
      } else {
        let v = rng.below(1000)
        t = @ptree.set(pos_of(n), v, t)
        model[n] = v
      }
    }
    for n in 1..=200 {
      assert_eq(@ptree.get(pos_of(n), t), model.get(n))
    }
    for n in 1..=200 {
      t = @ptree.remove(pos_of(n), t)
    }
    assert_true(t is Empty)
  }
}

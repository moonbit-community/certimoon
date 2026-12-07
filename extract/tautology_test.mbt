// The tautology checker of HOL Light's tutorial ("HOL as a functional
// programming language", hol-light.mbt's tutorial package), extracted and
// run. The tutorial defines if-then-else formulas, `norm` (by well-founded
// nested recursion), `taut` and `tautology`, and proves
//
//   TAUTOLOGY: ∀ e : Ite, tautology(e) == (∀ v : (Num) -> Bool, holds(v, e))
//
// `__snapshot__/tautology.mbt` is what the extractor makes of them, and
// `tautology/generated.mbt` links to it, as for the sample.

///|
priv struct Taut {
  ext : @extract.Extraction
  eval : (@kernel.Term) -> @kernel.Thm raise
}

///|
let taut_state : Ref[Taut?] = Ref::{ val: None }

///|
fn taut_hol() -> Taut raise {
  if taut_state.val is Some(h) {
    return h
  }
  @lib.verbose.val = false
  @tutorial.load()
  let defs = [
    @lists.thm("MEM"),
    @tutorial.thm("norm"),
    @tutorial.thm("taut"),
    @tutorial.thm("tautology"),
    @tutorial.thm("holds"),
  ]
  let ext = @extract.Extraction::new()
  ext.add_datatype("ite")
  for d in defs {
    ext.add_definition(d)
  }
  ext.rename("MEM", "mem")
  // compute: the definitions, equality of constructors, and of numbers
  let cs = @compute.bool_compset(())
  let ths = defs.copy()
  ths.push(@ind_types.injectivity("ite"))
  ths.push(@lists.thm("CONS_11"))
  ths.push(@pair.thm("PAIR_EQ"))
  for th in [@ind_types.distinctness("ite"), @lists.thm("NOT_CONS_NIL")] {
    for c in @bool.conjuncts_rule(th) {
      let ne = @bool.spec_all(c)
      ths.push(@bool.eqf_intro(ne))
      ths.push(@bool.eqf_intro(@equal.gsym(ne)))
    }
  }
  @compute.add_thms(@list.List(ths), cs)
  @compute.add_conv(
    (@kernel.mk_const("=", @list.List([])), 2L, t => arith_conv('=', t)),
    cs,
  )
  @compute.set_skip(cs, @kernel.mk_const("NUMERAL", @list.List([])), None)
  let h : Taut = { ext, eval: @compute.cbv_conv(cs) }
  taut_state.val = Some(h)
  h
}

///|
test "extract the tautology checker" (t : @test.Test) {
  t.write(taut_hol().ext.to_moonbit())
  t.snapshot(filename="tautology.mbt")
}

///|
/// A formula in the term syntax.
fn ite_s(e : @tautology.Ite) -> String {
  match e {
    False => "False"
    True => "True"
    Atomic(i) => "Atomic(" + i.to_string() + ")"
    Ite(b, x, y) => "Ite(" + ite_s(b) + ", " + ite_s(x) + ", " + ite_s(y) + ")"
  }
}

// The connectives as if-then-else formulas (the tutorial's HOLDS_BACK).

///|
fn atom(i : Int) -> @tautology.Ite {
  Atomic(BigInt::from_int(i))
}

///|
fn not_(p : @tautology.Ite) -> @tautology.Ite {
  Ite(p, False, True)
}

///|
fn and_(p : @tautology.Ite, q : @tautology.Ite) -> @tautology.Ite {
  Ite(p, q, False)
}

///|
fn or_(p : @tautology.Ite, q : @tautology.Ite) -> @tautology.Ite {
  Ite(p, True, q)
}

///|
fn imp(p : @tautology.Ite, q : @tautology.Ite) -> @tautology.Ite {
  Ite(p, q, True)
}

///|
fn iff(p : @tautology.Ite, q : @tautology.Ite) -> @tautology.Ite {
  Ite(p, q, not_(q))
}

///|
/// Formulas over atoms 1 and 2: the atoms and constants, and every
/// `Ite` of them.
fn small_formulas() -> Array[@tautology.Ite] {
  let base : Array[@tautology.Ite] = [False, True, atom(1), atom(2)]
  let out = base.copy()
  for b in base {
    for x in base {
      for y in base {
        out.push(Ite(b, x, y))
      }
    }
  }
  out
}

///|
test "the extracted checker agrees with compute" {
  let h = taut_hol()
  let p = atom(1)
  let q = atom(2)
  let formulas = small_formulas()
  for e in [
    or_(p, not_(p)),
    imp(and_(imp(p, q), p), q),
    iff(and_(p, q), and_(q, p)),
    imp(or_(p, q), p),
    Ite(Ite(p, q, False), Ite(q, p, False), True),
  ] {
    formulas.push(e)
  }
  let failures = []
  for e in formulas {
    for (call, got) in [
      ("tautology(" + ite_s(e) + ")", if @tautology.tautology(e) { "true" } else { "false" }),
      ("norm(" + ite_s(e) + ")", ite_s(@tautology.norm(e))),
    ] {
      let th = (h.eval)(tm(call))
      if !@basics.aconv(@equal.rhs(@kernel.concl(th)), tm(got)) {
        failures.push(
          call + "\n  compute: " +
          @term_syntax.print_term(@equal.rhs(@kernel.concl(th))) +
          "\n  moonbit: " +
          got,
        )
      }
    }
  }
  if !failures.is_empty() {
    fail(failures.join("\n"))
  }
  inspect(formulas.length() * 2, content=(
    #|146
  ))
}

///|
/// Whether `e`, over atoms 1 to `n`, holds under every assignment: what
/// TAUTOLOGY says `tautology` decides, by brute force with the extracted
/// `holds`.
fn holds_everywhere(e : @tautology.Ite, n : Int) -> Bool {
  for bits in 0..<(1 << n) {
    let v = (i : BigInt) => ((bits >> (i.to_int() - 1)) & 1) == 1
    if !@tautology.holds(v, e) {
      return false
    }
  }
  true
}

///|
/// A pseudo-random formula over atoms 1 to 4, of depth at most `depth`.
fn random_formula(depth : Int, seed : Ref[Int]) -> @tautology.Ite {
  seed.val = (seed.val * 1103515245 + 12345) & 0x7FFFFFFF
  let r = seed.val >> 8
  if depth == 0 || r % 3 == 0 {
    match r % 16 {
      0 => False
      1 => True
      _ => atom(1 + (r >> 4) % 4)
    }
  } else {
    let b = random_formula(depth - 1, seed)
    let x = random_formula(depth - 1, seed)
    let y = random_formula(depth - 1, seed)
    Ite(b, x, y)
  }
}

///|
test "the extracted checker decides what TAUTOLOGY says" {
  let _ = taut_hol()
  // TAUTOLOGY is a theorem: tautology(e) == (∀ v, holds(v, e))
  inspect(
    @term_syntax.print_term(@kernel.concl(@tutorial.thm("TAUTOLOGY"))),
    content=(
      #|∀ e : Ite, tautology(e) == (∀ v : (Num) -> Bool, holds(v, e))
    ),
  )
  // the tutorial's example: v(1) || ... || v(6) || !v(1) || ... || !v(6)
  let mut big : @tautology.Ite = False
  for i = 6; i >= 1; i = i - 1 {
    big = or_(not_(atom(i)), big)
  }
  for i = 6; i >= 1; i = i - 1 {
    big = or_(atom(i), big)
  }
  inspect(@tautology.tautology(big), content="true")
  inspect(holds_everywhere(big, 6), content="true")
  // pseudo-random formulas over 4 atoms, against brute force
  let seed = Ref::{ val: 12345 }
  let mut agree = 0
  let mut tautologies = 0
  for _ in 0..<2000 {
    let e = random_formula(4, seed)
    let t = @tautology.tautology(e)
    if t == holds_everywhere(e, 4) {
      agree += 1
    }
    if t {
      tautologies += 1
    }
  }
  inspect("\{agree} agree, \{tautologies} tautologies", content=(
    #|2000 agree, 49 tautologies
  ))
}

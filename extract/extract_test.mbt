// The extractor on a sample of HOL definitions. `sample.mbt` (in
// __snapshot__) is what it extracts from them; `sample/generated.mbt` is a
// link to that file, so the package `sample` compiles exactly the snapshot.
// After changing the extractor, update the snapshot with
// `moon test -u -p moonbit-community/certimoon/extract`.
//
// The differential test then runs the compiled functions on sample inputs
// and checks each result against HOL `compute` on the same call.

///|
fn tm(s : String) -> @kernel.Term raise {
  @term_syntax.parse_term(s)
}

///|
/// The definitions extracted, in the term syntax, by what they cover.
let definitions : Array[String] = [
  // lists
  "(count_below : (Num, List[Num]) -> Num)(n, []) == 0 && count_below(n, CONS(h, t)) == (if h < n { 1 } else { 0 }) + count_below(n, t)",
  "(lookup : (A, List[(A, B)]) -> Option[B])(k, []) == NONE && lookup(k, CONS((k2, v), t)) == (if k == k2 { SOME(v) } else { lookup(k, t) })",
  "(swap : ((A, B)) -> (B, A))((a, b)) == (b, a)",
  // higher order: a lambda, and partially applied constants
  "(add_all : (Num, List[Num]) -> List[Num])(k, l) == MAP((x : Num) => x + k, l)",
  "(incs : (List[Num]) -> List[Num])(l) == MAP(SUC, l)",
  "(prefixes : (List[Num]) -> List[List[Num]])(l) == MAP(APPEND(l), [l, REVERSE(l)])",
  "(sq2 : (Num) -> Num)(n) == LET((x : Num) => LET_END(x + x), n * n)",
  // a recursive datatype
  "(tsum : (Tree) -> Num)(Leaf(n)) == n && tsum(Node(l, r)) == tsum(l) + tsum(r)",
  "(mirror : (Tree) -> Tree)(Leaf(n)) == Leaf(n) && mirror(Node(l, r)) == Node(mirror(r), mirror(l))",
  "(leaves : (Tree) -> List[Num])(Leaf(n)) == [n] && leaves(Node(l, r)) == APPEND(leaves(l), leaves(r))",
  "(symmetric : (Tree) -> Bool)(t) == (mirror(t) == t)",
  // words
  "(mix32 : (Word[32], Word[32]) -> Word[32])(x, y) == word_xor(word_add(x, word_shl(y, 3)), word_ushr(x, 5))",
  "(w32_cmps : (Word[32], Word[32]) -> List[Bool])(x, y) == [word_ult(x, y), word_ule(x, y), word_ugt(x, y), word_uge(x, y), word_ilt(x, y), word_ile(x, y), word_igt(x, y), word_ige(x, y), x == y]",
  "(w64_cmps : (Word[64], Word[64]) -> List[Bool])(x, y) == [word_ult(x, y), word_ule(x, y), word_ugt(x, y), word_uge(x, y), word_ilt(x, y), word_ile(x, y), word_igt(x, y), word_ige(x, y), x == y]",
  "(widen : (Word[32]) -> (Word[64], Word[64], Num))(x) == (word_zx(x), word_sx(x), val(x))",
  "(narrow : (Word[64]) -> (Word[32], Word[32], Num))(z) == (word_zx(z), word_sx(z), val(z))",
  // num, int and bool
  "(num_cmps : (Num, Num) -> List[Bool])(a, b) == [a < b, a <= b, a > b, a >= b, a == b]",
  "(int_cmps : (Int, Int) -> List[Bool])(i, j) == [int_lt(i, j), int_le(i, j), int_gt(i, j), int_ge(i, j), i == j]",
  "(bool_ops : (Bool, Bool) -> List[Bool])(p, q) == [!p, p && q, p || q, p → q, p == q]",
  // well-founded recursion
  "(lg : (Num) -> Num)(n) == (if n < 2 { 0 } else { 1 + lg(DIV(n, 2)) })",
  "(euclid : (Num, Num) -> Num)(m, n) == (if n == 0 { m } else { euclid(n, MOD(m, n)) })",
]

///|
/// The arithmetic of the mapping table, as terms in `x`, `y` and `n`. A
/// selector `f(k, x, y, n)` returns the k-th, so that each `compute` call
/// makes one number: compute's stack use grows with the size of the term.
let word_ops : Array[String] = [
  "word_add(x, y)", "word_sub(x, y)", "word_mul(x, y)", "word_neg(x)", "word_not(x)",
  "word_and(x, y)", "word_or(x, y)", "word_xor(x, y)", "word_shl(x, n)", "word_ushr(x, n)",
  "word_ishr(x, n)", "word_udiv(x, y)", "word_umod(x, y)", "word(n)", "word(18446744073709551621)",
]

///|
let num_ops : Array[String] = [
  "x + y", "x - y", "x * y", "DIV(x, y)", "MOD(x, y)", "EXP(x, 3)", "SUC(x)", "PRE(x)",
]

///|
let int_ops : Array[String] = [
  "int_add(x, y)", "int_sub(x, y)", "int_mul(x, y)", "int_neg(x)", "int_abs(x)", "div(x, y)",
  "rem(x, y)", "int_pow(x, 3)", "int_of_num(num_of_int(int_abs(y)))",
]

///|
/// `(name : (Num, t, t, Num) -> t)(k, x, y, n) == (if k == 0 { ops[0] } else ...)`
fn selector(name : String, t : String, ops : Array[String]) -> String {
  let mut body = ops[ops.length() - 1]
  for k = ops.length() - 2; k >= 0; k = k - 1 {
    body = "(if k == " + k.to_string() + " { " + ops[k] + " } else { " + body + " })"
  }
  "(" + name + " : (Num, " + t + ", " + t + ", Num) -> " + t + ")(k, x, y, n) == " + body
}

///|
priv struct Hol {
  ext : @extract.Extraction
  eval : (@kernel.Term) -> @kernel.Thm raise
}

///|
let hol_state : Ref[Hol?] = Ref::{ val: None }

///|
/// Constants `compute` evaluates with HOL's arithmetic conversions, with
/// their numbers of arguments and the conversion: `n` num, `i` int, `w`
/// words, `=` by the type compared.
let arith : Array[(String, Int, Char)] = [
  ("SUC", 1, 'n'), ("PRE", 1, 'n'), ("+", 2, 'n'), ("*", 2, 'n'), ("-", 2, 'n'),
  ("DIV", 2, 'n'), ("MOD", 2, 'n'), ("EXP", 2, 'n'), ("<", 2, 'n'), ("<=", 2, 'n'),
  (">", 2, 'n'), (">=", 2, 'n'), ("=", 2, '='), ("int_neg", 1, 'i'), ("int_abs", 1, 'i'),
  ("num_of_int", 1, 'i'), ("int_add", 2, 'i'), ("int_sub", 2, 'i'), ("int_mul", 2, 'i'),
  ("div", 2, 'i'), ("rem", 2, 'i'), ("int_pow", 2, 'i'), ("int_lt", 2, 'i'), ("int_le", 2, 'i'),
  ("int_gt", 2, 'i'), ("int_ge", 2, 'i'), ("word", 1, 'w'), ("val", 1, 'w'), ("word_add", 2, 'w'),
  ("word_sub", 2, 'w'), ("word_mul", 2, 'w'), ("word_neg", 1, 'w'), ("word_not", 1, 'w'),
  ("word_and", 2, 'w'), ("word_or", 2, 'w'), ("word_xor", 2, 'w'), ("word_shl", 2, 'w'),
  ("word_ushr", 2, 'w'), ("word_ishr", 2, 'w'), ("word_udiv", 2, 'w'), ("word_umod", 2, 'w'),
  ("word_ult", 2, 'w'), ("word_ule", 2, 'w'), ("word_ugt", 2, 'w'), ("word_uge", 2, 'w'),
  ("word_ilt", 2, 'w'), ("word_ile", 2, 'w'), ("word_igt", 2, 'w'), ("word_ige", 2, 'w'),
  ("word_zx", 1, 'w'), ("word_sx", 1, 'w'),
]

///|
/// The arithmetic conversion `kind` (see `arith`) on `t`, failing when it
/// does not change `t`.
fn arith_conv(kind : Char, t : @kernel.Term) -> @kernel.Thm raise {
  let kind = if kind == '=' {
    match t {
      Comb(Comb(_, a), _) =>
        match @kernel.type_of(a) {
          Tyapp("num", _) => 'n'
          Tyapp("int", _) => 'i'
          Tyapp("word", _) => 'w'
          _ => raise Failure("not arithmetic")
        }
      _ => raise Failure("not arithmetic")
    }
  } else {
    kind
  }
  let th = match kind {
    'n' => @calc_num.num_reduce_conv(t)
    'i' => @int.int_reduce_conv(t)
    _ => @words.word_reduce_conv(t)
  }
  if @basics.aconv(@equal.rhs(@kernel.concl(th)), t) {
    raise Failure("no arithmetic")
  }
  th
}

///|
fn hol() -> Hol raise {
  if hol_state.val is Some(h) {
    return h
  }
  @lib.verbose.val = false
  @words.load()
  let _ = @ind_types.define_type("enum Tree { Leaf(Num); Node(Tree, Tree) }")
  let defs = [
    @lists.thm("APPEND"),
    @lists.thm("REVERSE"),
    @lists.thm("LENGTH"),
    @lists.thm("MAP"),
    @lists.thm("HD"),
  ]
  let selectors = [
    selector("w32_op", "Word[32]", word_ops),
    selector("w64_op", "Word[64]", word_ops),
    selector("num_op", "Num", num_ops),
    selector("int_op", "Int", int_ops),
  ]
  for s in definitions + selectors {
    defs.push(@define.define_(tm(s)))
  }
  let ext = @extract.Extraction::new()
  ext.add_datatype("tree")
  for d in defs {
    ext.add_definition(d)
  }
  for r in [
    ("APPEND", "append"),
    ("REVERSE", "reverse"),
    ("LENGTH", "length"),
    ("MAP", "map"),
    ("HD", "hd"),
  ] {
    ext.rename(r.0, r.1)
  }
  // compute: the definitions, equality of constructors, and arithmetic
  let cs = @compute.bool_compset(())
  let ths = defs.copy()
  for th in [
    @ind_types.injectivity("tree"),
    @lists.thm("CONS_11"),
    @ind_types.thm("option_INJ"),
    @pair.thm("PAIR_EQ"),
    // what int_reduce_conv leaves: division by zero, and num_of_int
    @int.thm("INT_DIV_0"),
    @int.thm("INT_REM_0"),
    @int.thm("NUM_OF_INT_OF_NUM"),
    @pair.thm("LET_END_DEF"),
  ] {
    ths.push(th)
  }
  for th in [
    @ind_types.distinctness("tree"),
    @lists.thm("NOT_CONS_NIL"),
    @ind_types.thm("option_DISTINCT"),
  ] {
    for c in @bool.conjuncts_rule(th) {
      let ne = @bool.spec_all(c)
      ths.push(@bool.eqf_intro(ne))
      ths.push(@bool.eqf_intro(@equal.gsym(ne)))
    }
  }
  @compute.add_thms(@list.List(ths), cs)
  for a in arith {
    let (name, arity, kind) = a
    @compute.add_conv(
      (@kernel.mk_const(name, @list.List([])), arity.to_int64(), t => arith_conv(kind, t)),
      cs,
    )
  }
  // numerals are values: evaluating inside them only costs stack
  @compute.set_skip(cs, @kernel.mk_const("NUMERAL", @list.List([])), None)
  let h : Hol = { ext, eval: @compute.cbv_conv(cs) }
  hol_state.val = Some(h)
  h
}

///|
test "extract the sample" (t : @test.Test) {
  t.write(hol().ext.to_moonbit())
  t.snapshot(filename="sample.mbt")
}

// Values as HOL terms, in the term syntax: what `compute` should return
// when the extracted code returns them.

///|
fn num_s(n : BigInt) -> String {
  n.to_string()
}

///|
fn int_s(i : BigInt) -> String {
  if i < 0N {
    "-(int_of_num(" + (-i).to_string() + "))"
  } else {
    "int_of_num(" + i.to_string() + ")"
  }
}

///|
fn w32_s(w : UInt) -> String {
  "(word(" + w.to_string() + ") : Word[32])"
}

///|
fn w64_s(w : UInt64) -> String {
  "(word(" + w.to_string() + ") : Word[64])"
}

///|
fn bool_s(b : Bool) -> String {
  if b {
    "true"
  } else {
    "false"
  }
}

///|
fn[T] list_s(l : @list.List[T], f : (T) -> String, ty : String) -> String {
  if l.is_empty() {
    "([] : List[" + ty + "])"
  } else {
    "[" + l.iter().map(f).collect().join(", ") + "]"
  }
}

///|
fn tree_s(t : @sample.Tree) -> String {
  match t {
    Leaf(n) => "Leaf(" + num_s(n) + ")"
    Node(l, r) => "Node(" + tree_s(l) + ", " + tree_s(r) + ")"
  }
}

///|
fn nums(xs : Array[BigInt]) -> @list.List[BigInt] {
  @list.List(xs)
}

///|
/// Checks `compute` against the extracted code: each call (in the term
/// syntax) must evaluate to the term for the value MoonBit computed.
priv struct Diff {
  mut checks : Int
  failures : Array[String]
}

///|
fn Diff::check(self : Diff, call : String, expected : String) -> Unit raise {
  let th = (hol().eval)(tm(call))
  let (l, got) = @kernel.dest_eq(@kernel.concl(th))
  if !@basics.aconv(l, tm(call)) {
    raise Failure("compute evaluated something else: " + call)
  }
  self.checks += 1
  if !@basics.aconv(got, tm(expected)) {
    self.failures.push(
      call + "\n  compute: " + @term_syntax.print_term(got) + "\n  moonbit: " + expected,
    )
  }
}

///|
test "extracted code agrees with compute" {
  let d : Diff = { checks: 0, failures: [] }
  let big = 2N.pow(70N)
  // lists
  let l = nums([1N, 7N, 3N, 5N, 2N])
  let ls = list_s(l, num_s, "Num")
  let empty = list_s(nums([]), num_s, "Num")
  d.check("count_below(5, " + ls + ")", num_s(@sample.count_below(5N, l)))
  d.check("count_below(5, " + empty + ")", num_s(@sample.count_below(5N, nums([]))))
  d.check("REVERSE(" + ls + ")", list_s(@sample.reverse(l), num_s, "Num"))
  d.check("LENGTH(" + ls + ")", num_s(@sample.length(l)))
  d.check("HD(" + ls + ")", num_s(@sample.hd(l)))
  d.check("APPEND(" + ls + ", [9])", list_s(@sample.append(l, nums([9N])), num_s, "Num"))
  let table = @list.List([(1N, 10N), (2N, 20N), (2N, 30N)])
  let table_s = "[(1, 10), (2, 20), (2, 30)]"
  for k in [1N, 2N, 3N] {
    let got = match @sample.lookup(k, table) {
      Some(v) => "SOME(" + num_s(v) + ")"
      None => "(NONE : Option[Num])"
    }
    d.check("lookup(" + num_s(k) + ", " + table_s + ")", got)
  }
  let (a, b) = @sample.swap((1N, true))
  d.check("swap((1, true))", "(" + bool_s(a) + ", " + num_s(b) + ")")
  d.check("add_all(3, " + ls + ")", list_s(@sample.add_all(3N, l), num_s, "Num"))
  d.check("incs(" + ls + ")", list_s(@sample.incs(l), num_s, "Num"))
  d.check(
    "prefixes([1, 2])",
    list_s(@sample.prefixes(nums([1N, 2N])), x => list_s(x, num_s, "Num"), "List[Num]"),
  )
  d.check("sq2(7)", num_s(@sample.sq2(7N)))
  // the datatype
  let trees : Array[@sample.Tree] = [
    Leaf(3N),
    Node(Leaf(1N), Node(Leaf(2N), Leaf(3N))),
    Node(Leaf(1N), Leaf(1N)),
    Node(Node(Leaf(1N), Leaf(2N)), Node(Leaf(2N), Leaf(1N))),
  ]
  for t in trees {
    let s = tree_s(t)
    d.check("tsum(" + s + ")", num_s(@sample.tsum(t)))
    d.check("mirror(" + s + ")", tree_s(@sample.mirror(t)))
    d.check("leaves(" + s + ")", list_s(@sample.leaves(t), num_s, "Num"))
    d.check("symmetric(" + s + ")", bool_s(@sample.symmetric(t)))
  }
  // words
  let w32 : Array[UInt] = [0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 123456789]
  let w64 : Array[UInt64] = [
    0, 1, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF, 1234567890123456789,
  ]
  let shifts = [0N, 1N, 5N, 31N, 32N, 33N, 63N, 64N, 100N]
  for i, x in w32 {
    let y = w32[(i + 2) % w32.length()]
    let n = shifts[i]
    let args = w32_s(x) + ", " + w32_s(y)
    d.check("mix32(" + args + ")", w32_s(@sample.mix32(x, y)))
    for k in 0..<word_ops.length() {
      let call = "(" + num_s(BigInt::from_int(k)) + ", " + args + ", " + num_s(n) + ")"
      d.check("w32_op" + call, w32_s(@sample.w32_op(BigInt::from_int(k), x, y, n)))
    }
    d.check("w32_cmps(" + args + ")", list_s(@sample.w32_cmps(x, y), bool_s, "Bool"))
    d.check("w32_cmps(" + w32_s(x) + ", " + w32_s(x) + ")", list_s(@sample.w32_cmps(x, x), bool_s, "Bool"))
    let z = w64[i]
    let z2 = w64[(i + 2) % w64.length()]
    let args64 = w64_s(z) + ", " + w64_s(z2)
    let n64 = shifts[shifts.length() - 1 - i]
    for k in 0..<word_ops.length() {
      let call = "(" + num_s(BigInt::from_int(k)) + ", " + args64 + ", " + num_s(n64) + ")"
      d.check("w64_op" + call, w64_s(@sample.w64_op(BigInt::from_int(k), z, z2, n64)))
    }
    d.check("w64_cmps(" + args64 + ")", list_s(@sample.w64_cmps(z, z2), bool_s, "Bool"))
    let (a, (b, c)) = @sample.widen(x)
    d.check("widen(" + w32_s(x) + ")", "(" + w64_s(a) + ", " + w64_s(b) + ", " + num_s(c) + ")")
    let (a, (b, c)) = @sample.narrow(z)
    d.check("narrow(" + w64_s(z) + ")", "(" + w32_s(a) + ", " + w32_s(b) + ", " + num_s(c) + ")")
  }
  // num, int, bool
  for a in [0N, 1N, 7N, big] {
    for b in [0N, 2N, 7N] {
      let args = num_s(a) + ", " + num_s(b)
      for k in 0..<num_ops.length() {
        let kk = BigInt::from_int(k)
        d.check(
          "num_op(" + num_s(kk) + ", " + args + ", 0)",
          num_s(@sample.num_op(kk, a, b, 0N)),
        )
      }
      d.check("num_cmps(" + args + ")", list_s(@sample.num_cmps(a, b), bool_s, "Bool"))
    }
  }
  for p in [(7N, 2N), (-7N, 2N), (7N, -2N), (-7N, -2N), (5N, 0N), (-5N, 0N), (0N, 3N), (-6N, 3N), (-(2N.pow(40N)), 7N)] {
    let (i, j) = p
    let args = int_s(i) + ", " + int_s(j)
    for k in 0..<int_ops.length() {
      let kk = BigInt::from_int(k)
      d.check(
        "int_op(" + num_s(kk) + ", " + args + ", 0)",
        int_s(@sample.int_op(kk, i, j, 0N)),
      )
    }
    d.check("int_cmps(" + args + ")", list_s(@sample.int_cmps(i, j), bool_s, "Bool"))
  }
  for p in [true, false] {
    for q in [true, false] {
      d.check(
        "bool_ops(" + bool_s(p) + ", " + bool_s(q) + ")",
        list_s(@sample.bool_ops(p, q), bool_s, "Bool"),
      )
    }
  }
  // well-founded recursion
  for n in [0N, 1N, 2N, 3N, 8N, 1000N] {
    d.check("lg(" + num_s(n) + ")", num_s(@sample.lg(n)))
  }
  for p in [(12N, 18N), (0N, 5N), (5N, 0N), (1071N, 462N)] {
    d.check("euclid(" + num_s(p.0) + ", " + num_s(p.1) + ")", num_s(@sample.euclid(p.0, p.1)))
  }
  if !d.failures.is_empty() {
    fail(d.failures.join("\n"))
  }
  inspect(d.checks, content="458")
}

///|
/// `f` must fail with a message containing `msg`.
fn rejects(what : String, msg : String, f : () -> Unit raise) -> Unit raise {
  let got = try {
    f()
    None
  } catch {
    e => Some(e.to_string())
  }
  match got {
    None => fail(what + ": accepted")
    Some(s) => if !s.contains(msg) { fail(what + ": " + s) }
  }
}

///|
/// One definition extracted alone, to MoonBit.
fn extract_alone(th : @kernel.Thm) -> Unit raise {
  let ext = @extract.Extraction::new()
  ext.add_definition(th)
  ext.to_moonbit() |> ignore
}

///|
test "the extractor rejects what it cannot vouch for" {
  let _ = hol()
  let length = @lists.thm("LENGTH")
  // an equation under hypotheses
  rejects("hypotheses", "hypotheses", () => {
    extract_alone(@kernel.assume_rule(tm("LENGTH(([] : List[Num])) == 0")))
  })
  // equations about an instance of a polymorphic constant
  let num = @kernel.mk_type("num", @list.List([]))
  rejects("instance", "instance", () => {
    extract_alone(@kernel.inst_type(@list.List([(num, @kernel.mk_vartype("A"))]), length))
  })
  // a pattern that uses a variable twice: both(x, x) == (x == x)
  let both = @define.define_(tm("(both : (Num, Num) -> Bool)(x, y) == (x == y)"))
  rejects("non-linear", "twice", () => {
    let y_to_x = @list.List([(tm("(x : Num)"), tm("(y : Num)"))])
    extract_alone(@kernel.inst_rule(y_to_x, @bool.spec_all(both)))
  })
  // numeral and SUC patterns
  let isz = @define.define_(tm("(isz : (Num) -> Bool)(0) == true && isz(SUC(n)) == false"))
  rejects("numeral pattern", "unsupported pattern", () => extract_alone(isz))
  // a constant neither in the table nor extracted
  let low = @define.define_(tm("(low : (Num, Num) -> Num)(a, b) == MIN(a, b)"))
  rejects("unextracted constant", "MIN", () => extract_alone(low))
  // a type not in the table
  let w16 = @define.define_(tm("(w16 : (Word[16]) -> Word[16])(x) == word_add(x, x)"))
  rejects("16-bit words", "neither", () => extract_alone(w16))
  // equality on functions
  let feq = @define.define_(
    tm("(feq : ((Num) -> Num, (Num) -> Num) -> Bool)(f, g) == (f == g)"),
  )
  rejects("function equality", "no decidable equality", () => extract_alone(feq))
  // a definition added twice
  rejects("twice", "defined twice", () => {
    let ext = @extract.Extraction::new()
    ext.add_definition(both)
    ext.add_definition(both)
  })
}

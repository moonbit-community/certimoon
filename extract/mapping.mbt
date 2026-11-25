// The trusted part of the extractor: which MoonBit type stands for each
// HOL type, and which MoonBit code computes each HOL constant that is not
// extracted from its definition. Everything else the extractor emits is
// read off a theorem. README.md lists this table; keep the two in step.
//
// Representation (each map is injective):
//   bool                Bool
//   num                 BigInt, always >= 0
//   int                 BigInt
//   (32)word, (64)word  UInt, UInt64 (the bits of the word)
//   (A)list             @list.List[A]
//   (A)option           Option[A]
//   A # B               (A, B)
//   A -> B              (A) -> B

///|
/// The width of `:(N)word` when N is 32 or 64.
fn word_bits(ty : @kernel.HolType) -> Int? {
  match ty {
    Tyapp("word", More(n, tail=Empty)) =>
      match (try Some(@basics.dest_finty(n)) catch { _ => None }) {
        Some(k) =>
          match @num.string_of_num(k) {
            "32" => Some(32)
            "64" => Some(64)
            _ => None
          }
        None => None
      }
    _ => None
  }
}

///|
/// The MoonBit type for a HOL type of the table, given how to translate
/// its arguments; `None` when the table does not have it.
fn builtin_type(
  ty : @kernel.HolType,
  sub : (@kernel.HolType) -> String raise,
) -> String? raise {
  if word_bits(ty) is Some(k) {
    return Some(if k == 32 { "UInt" } else { "UInt64" })
  }
  match ty {
    Tyapp("bool", Empty) => Some("Bool")
    Tyapp("num", Empty) => Some("BigInt")
    Tyapp("int", Empty) => Some("BigInt")
    Tyapp("list", More(a, tail=Empty)) => Some("@list.List[" + sub(a) + "]")
    Tyapp("option", More(a, tail=Empty)) => Some("Option[" + sub(a) + "]")
    Tyapp("prod", More(a, tail=More(b, tail=Empty))) =>
      Some("(" + sub(a) + ", " + sub(b) + ")")
    Tyapp("fun", More(a, tail=More(b, tail=Empty))) =>
      Some("(" + sub(a) + ") -> " + sub(b))
    _ => None
  }
}

///|
/// HOL type constants the table maps: their constructors are not
/// extracted.
let builtin_type_names : Array[String] = [
  "bool", "num", "int", "word", "list", "option", "prod", "fun",
]

///|
/// A constructor of the table's types: its number of arguments, its code
/// as an expression given the MoonBit type of the whole value and the
/// arguments' code, and as a pattern given the argument patterns.
priv struct Ctor_ {
  arity : Int
  expr : (String, Array[String]) -> String
  pat : (Array[String]) -> String
}

///|
/// The constructors of `bool`, `list`, `option` and pairs: `None` for any
/// other constant.
fn builtin_ctor(name : String, ty : @kernel.HolType) -> Ctor_? {
  // the type of the constructed value
  let res = match name {
    "T" | "F" | "NIL" | "NONE" => ty
    "SOME" => split_fun(ty, 1).map(p => p.1).unwrap_or(ty)
    _ => split_fun(ty, 2).map(p => p.1).unwrap_or(ty)
  }
  match (name, res) {
    ("T", Tyapp("bool", Empty)) =>
      Some({ arity: 0, expr: (_, _) => "true", pat: _ => "true" })
    ("F", Tyapp("bool", Empty)) =>
      Some({ arity: 0, expr: (_, _) => "false", pat: _ => "false" })
    ("NIL", Tyapp("list", _)) =>
      Some({
        arity: 0,
        expr: (t, _) => "(@list.List([]) : " + t + ")",
        pat: _ => "@list.Empty",
      })
    ("CONS", Tyapp("list", _)) =>
      Some({
        arity: 2,
        expr: (_, a) => "@list.List::cons(" + a[0] + ", " + a[1] + ")",
        pat: p => "@list.More(" + p[0] + ", tail=" + p[1] + ")",
      })
    ("NONE", Tyapp("option", _)) =>
      Some({ arity: 0, expr: (t, _) => "(None : " + t + ")", pat: _ => "None" })
    ("SOME", Tyapp("option", _)) =>
      Some({
        arity: 1,
        expr: (_, a) => "Some(" + a[0] + ")",
        pat: p => "Some(" + p[0] + ")",
      })
    (",", Tyapp("prod", _)) =>
      Some({
        arity: 2,
        expr: (_, a) => "(" + a[0] + ", " + a[1] + ")",
        pat: p => "(" + p[0] + ", " + p[1] + ")",
      })
    _ => None
  }
}

///|
/// The constructors of each type of the table that has them, with their
/// numbers of arguments: for deciding whether a match is exhaustive.
fn builtin_signature(name : String) -> Array[(String, Int)]? {
  match name {
    "T" | "F" => Some([("T", 0), ("F", 0)])
    "NIL" | "CONS" => Some([("NIL", 0), ("CONS", 2)])
    "NONE" | "SOME" => Some([("NONE", 0), ("SOME", 1)])
    "," => Some([(",", 2)])
    _ => None
  }
}

///|
/// A constant of the table at one type: how many arguments it takes, the
/// code for it applied to them, and the prelude helpers that code calls.
priv struct Op {
  arity : Int
  emit : (Array[String]) -> String
  helpers : Array[String]
}

///|
fn op(arity : Int, emit : (Array[String]) -> String, helpers? : Array[String] = []) -> Op {
  { arity, emit, helpers }
}

///|
fn infix(o : String) -> Op {
  op(2, a => "(" + a[0] + " " + o + " " + a[1] + ")")
}

///|
fn call(f : String) -> Op {
  op(helper_arity(f), a => f + "(" + a.join(", ") + ")", helpers=[f])
}

///|
/// The type `ty` split into `n` argument types and a result, or `None`.
fn split_fun(ty : @kernel.HolType, n : Int) -> (Array[@kernel.HolType], @kernel.HolType)? {
  let args = []
  let mut t = ty
  for _ in 0..<n {
    match t {
      Tyapp("fun", More(a, tail=More(b, tail=Empty))) => {
        args.push(a)
        t = b
      }
      _ => return None
    }
  }
  Some((args, t))
}

///|
/// Whether `ty` is the signature `sig`: one letter per argument, `>`, then
/// the result's letter; `b` bool, `n` num, `i` int, `w` the word type of
/// width `w`, `v` the word type of width `v`.
fn has_sig(ty : @kernel.HolType, sig : String, w : Int?, v : Int?) -> Bool {
  let cs = sig.to_array()
  let n = cs.length() - 2
  guard n >= 0 && cs[n] == '>' else { return false }
  guard split_fun(ty, n) is Some((args, res)) else { return false }
  fn ok(t : @kernel.HolType, c : Char) -> Bool {
    match c {
      'b' => t is Tyapp("bool", Empty)
      'n' => t is Tyapp("num", Empty)
      'i' => t is Tyapp("int", Empty)
      'w' => w is Some(_) && word_bits(t) == w
      'v' => v is Some(_) && word_bits(t) == v
      _ => false
    }
  }
  for i, a in args {
    if !ok(a, cs[i]) {
      return false
    }
  }
  ok(res, cs[n + 1])
}

///|
/// The table's code for constant `name` at type `ty`; `None` when the
/// table does not have the constant at that type.
fn builtin_op(name : String, ty : @kernel.HolType) -> Op? {
  // the word widths in the type, for the word operations
  let widths = word_widths(ty)
  let w = widths.get(0)
  let v = widths.get(1)
  let entry : (String, Op)? = match name {
    // bool (T and F are constructors, in builtin_ctor)
    "~" => Some(("b>b", op(1, a => "(!" + a[0] + ")")))
    "/\\" => Some(("bb>b", infix("&&")))
    "\\/" => Some(("bb>b", infix("||")))
    "==>" => Some(("bb>b", op(2, a => "(!" + a[0] + " || " + a[1] + ")")))
    // num
    "SUC" => Some(("n>n", op(1, a => "(" + a[0] + " + 1N)")))
    "PRE" => Some(("n>n", call("hol__num_pre")))
    "+" => Some(("nn>n", infix("+")))
    "*" => Some(("nn>n", infix("*")))
    "-" => Some(("nn>n", call("hol__num_sub")))
    "DIV" => Some(("nn>n", call("hol__num_div")))
    "MOD" => Some(("nn>n", call("hol__num_mod")))
    "EXP" => Some(("nn>n", op(2, a => a[0] + ".pow(" + a[1] + ")")))
    "<" => Some(("nn>b", infix("<")))
    "<=" => Some(("nn>b", infix("<=")))
    ">" => Some(("nn>b", infix(">")))
    ">=" => Some(("nn>b", infix(">=")))
    // int
    "int_of_num" => Some(("n>i", op(1, a => a[0])))
    "num_of_int" => Some(("i>n", call("hol__num_of_int")))
    "int_neg" => Some(("i>i", op(1, a => "(-" + a[0] + ")")))
    "int_abs" => Some(("i>i", call("hol__int_abs")))
    "int_add" => Some(("ii>i", infix("+")))
    "int_sub" => Some(("ii>i", infix("-")))
    "int_mul" => Some(("ii>i", infix("*")))
    "div" => Some(("ii>i", call("hol__int_div")))
    "rem" => Some(("ii>i", call("hol__int_rem")))
    "int_pow" => Some(("in>i", op(2, a => a[0] + ".pow(" + a[1] + ")")))
    "int_lt" => Some(("ii>b", infix("<")))
    "int_le" => Some(("ii>b", infix("<=")))
    "int_gt" => Some(("ii>b", infix(">")))
    "int_ge" => Some(("ii>b", infix(">=")))
    _ => None
  }
  if entry is Some((sig, o)) {
    return if has_sig(ty, sig, w, v) { Some(o) } else { None }
  }
  // words, at width 32 or 64
  guard w is Some(k) else { return None }
  let s = k.to_string()
  let ones = if k == 32 { "0xFFFFFFFFU" } else { "0xFFFFFFFFFFFFFFFFUL" }
  let zero = if k == 32 { "0U" } else { "0UL" }
  let signed = if k == 32 { "reinterpret_as_int" } else { "reinterpret_as_int64" }
  let entry : (String, Op)? = match name {
    "word" => Some(("n>w", call("hol__word" + s)))
    "val" => Some(("w>n", call("hol__val" + s)))
    "word_add" => Some(("ww>w", infix("+")))
    "word_sub" => Some(("ww>w", infix("-")))
    "word_mul" => Some(("ww>w", infix("*")))
    "word_neg" => Some(("w>w", op(1, a => "(" + zero + " - " + a[0] + ")")))
    "word_not" => Some(("w>w", op(1, a => "(" + a[0] + " ^ " + ones + ")")))
    "word_and" => Some(("ww>w", infix("&")))
    "word_or" => Some(("ww>w", infix("|")))
    "word_xor" => Some(("ww>w", infix("^")))
    "word_shl" => Some(("wn>w", call("hol__shl" + s)))
    "word_ushr" => Some(("wn>w", call("hol__ushr" + s)))
    "word_ishr" => Some(("wn>w", call("hol__ishr" + s)))
    "word_udiv" => Some(("ww>w", call("hol__udiv" + s)))
    "word_umod" => Some(("ww>w", call("hol__umod" + s)))
    "word_ult" => Some(("ww>b", infix("<")))
    "word_ule" => Some(("ww>b", infix("<=")))
    "word_ugt" => Some(("ww>b", infix(">")))
    "word_uge" => Some(("ww>b", infix(">=")))
    "word_ilt" => Some(("ww>b", signed_cmp("<", signed)))
    "word_ile" => Some(("ww>b", signed_cmp("<=", signed)))
    "word_igt" => Some(("ww>b", signed_cmp(">", signed)))
    "word_ige" => Some(("ww>b", signed_cmp(">=", signed)))
    _ => None
  }
  if entry is Some((sig, o)) {
    return if has_sig(ty, sig, w, v) { Some(o) } else { None }
  }
  // between the widths: (M)word -> (N)word, the argument's width first
  guard v is Some(k2) else { return None }
  let from = s
  let to = k2.to_string()
  match name {
    "word_zx" if has_sig(ty, "w>v", w, v) => Some(call("hol__zx" + from + "_" + to))
    "word_sx" if has_sig(ty, "w>v", w, v) => Some(call("hol__sx" + from + "_" + to))
    _ => None
  }
}

///|
fn signed_cmp(o : String, signed : String) -> Op {
  op(2, a => "(" + a[0] + "." + signed + "() " + o + " " + a[1] + "." + signed + "())")
}

///|
/// The widths of the word types in `ty`, in order of first occurrence.
fn word_widths(ty : @kernel.HolType) -> Array[Int] {
  let out = []
  fn go(t : @kernel.HolType) {
    match word_bits(t) {
      Some(k) => if !out.contains(k) { out.push(k) }
      None =>
        match t {
          Tyapp(_, args) => for a in args { go(a) }
          Tyvar(_) => ()
        }
    }
  }
  go(ty)
  out
}

///|
/// The prelude: helper functions the table's code calls, by name. Each is
/// emitted once into a program that uses it.
let helpers : Array[(String, Int, String)] = [
  (
    "hol__num_pre", 1, "fn hol__num_pre(a : BigInt) -> BigInt {\n  if a == 0N { 0N } else { a - 1N }\n}",
  ),
  (
    "hol__num_sub", 2, "fn hol__num_sub(a : BigInt, b : BigInt) -> BigInt {\n  if a >= b { a - b } else { 0N }\n}",
  ),
  (
    "hol__num_div", 2, "fn hol__num_div(a : BigInt, b : BigInt) -> BigInt {\n  if b == 0N { 0N } else { a / b }\n}",
  ),
  (
    "hol__num_mod", 2, "fn hol__num_mod(a : BigInt, b : BigInt) -> BigInt {\n  if b == 0N { a } else { a % b }\n}",
  ),
  (
    "hol__num_of_int", 1, "fn hol__num_of_int(a : BigInt) -> BigInt {\n  if a < 0N { abort(\"num_of_int: unspecified on a negative integer\") }\n  a\n}",
  ),
  (
    "hol__int_abs", 1, "fn hol__int_abs(a : BigInt) -> BigInt {\n  if a < 0N { -a } else { a }\n}",
  ),
  (
    "hol__int_rem", 2, "fn hol__int_rem(m : BigInt, n : BigInt) -> BigInt {\n  if n == 0N { return m }\n  let r = m % n\n  if r < 0N { r + (if n < 0N { -n } else { n }) } else { r }\n}",
  ),
  (
    "hol__int_div", 2, "fn hol__int_div(m : BigInt, n : BigInt) -> BigInt {\n  if n == 0N { 0N } else { (m - hol__int_rem(m, n)) / n }\n}",
  ),
  (
    "hol__word32", 1, "fn hol__word32(n : BigInt) -> UInt {\n  (n % 4294967296N).to_uint()\n}",
  ),
  (
    "hol__word64", 1, "fn hol__word64(n : BigInt) -> UInt64 {\n  (n % 18446744073709551616N).to_uint64()\n}",
  ),
  (
    "hol__val32", 1, "fn hol__val32(w : UInt) -> BigInt {\n  BigInt::from_uint(w)\n}",
  ),
  (
    "hol__val64", 1, "fn hol__val64(w : UInt64) -> BigInt {\n  BigInt::from_uint64(w)\n}",
  ),
  (
    "hol__shl32", 2, "fn hol__shl32(w : UInt, n : BigInt) -> UInt {\n  if n >= 32N { 0U } else { w << n.to_int() }\n}",
  ),
  (
    "hol__shl64", 2, "fn hol__shl64(w : UInt64, n : BigInt) -> UInt64 {\n  if n >= 64N { 0UL } else { w << n.to_int() }\n}",
  ),
  (
    "hol__ushr32", 2, "fn hol__ushr32(w : UInt, n : BigInt) -> UInt {\n  if n >= 32N { 0U } else { w >> n.to_int() }\n}",
  ),
  (
    "hol__ushr64", 2, "fn hol__ushr64(w : UInt64, n : BigInt) -> UInt64 {\n  if n >= 64N { 0UL } else { w >> n.to_int() }\n}",
  ),
  (
    "hol__ishr32", 2, "fn hol__ishr32(w : UInt, n : BigInt) -> UInt {\n  let k = if n >= 32N { 31 } else { n.to_int() }\n  (w.reinterpret_as_int() >> k).reinterpret_as_uint()\n}",
  ),
  (
    "hol__ishr64", 2, "fn hol__ishr64(w : UInt64, n : BigInt) -> UInt64 {\n  let k = if n >= 64N { 63 } else { n.to_int() }\n  (w.reinterpret_as_int64() >> k).reinterpret_as_uint64()\n}",
  ),
  (
    "hol__udiv32", 2, "fn hol__udiv32(a : UInt, b : UInt) -> UInt {\n  if b == 0U { 0U } else { a / b }\n}",
  ),
  (
    "hol__udiv64", 2, "fn hol__udiv64(a : UInt64, b : UInt64) -> UInt64 {\n  if b == 0UL { 0UL } else { a / b }\n}",
  ),
  (
    "hol__umod32", 2, "fn hol__umod32(a : UInt, b : UInt) -> UInt {\n  if b == 0U { a } else { a % b }\n}",
  ),
  (
    "hol__umod64", 2, "fn hol__umod64(a : UInt64, b : UInt64) -> UInt64 {\n  if b == 0UL { a } else { a % b }\n}",
  ),
  (
    "hol__zx32_64", 1, "fn hol__zx32_64(w : UInt) -> UInt64 {\n  w.to_uint64()\n}",
  ),
  (
    "hol__zx64_32", 1, "fn hol__zx64_32(w : UInt64) -> UInt {\n  w.to_uint()\n}",
  ),
  (
    "hol__sx32_64", 1, "fn hol__sx32_64(w : UInt) -> UInt64 {\n  w.reinterpret_as_int().to_int64().reinterpret_as_uint64()\n}",
  ),
  (
    "hol__sx64_32", 1, "fn hol__sx64_32(w : UInt64) -> UInt {\n  w.to_uint()\n}",
  ),
]

///|
fn helper_arity(f : String) -> Int {
  for h in helpers {
    if h.0 == f {
      return h.1
    }
  }
  abort("certimoon/extract: no prelude helper " + f)
}

///|
/// The code of a word literal `word(n)` of width `k`: `n` reduced modulo
/// 2^k, as in `word`'s definition.
fn word_literal(n : BigInt, k : Int) -> String {
  let m = n % 2N.pow(BigInt::from_int(k))
  m.to_string() + (if k == 32 { "U" } else { "UL" })
}

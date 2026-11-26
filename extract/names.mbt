// How HOL names become MoonBit names. Every map below is injective, and
// the kinds of name cannot collide with each other:
//
//   kept names       contain no `__`               (`size`, `Leaf`, `A`)
//   escaped names    `c__`, `v__`, `K__`, `T__`, `V__` + an escape
//   fresh variables  `f__<n>_` + an escape
//   generated        `a__<n>` (arguments), `hol__...` (the prelude)
//
// so a generated program never binds one HOL entity under another's name.

///|
/// MoonBit's keywords and reserved words, which a kept name must avoid.
let keywords : Array[String] = [
  "as", "async", "break", "catch", "const", "continue", "defer", "derive",
  "else", "enum", "extern", "false", "fn", "for", "guard", "if", "impl", "in",
  "is", "let", "loop", "match", "mut", "noraise", "priv", "pub", "raise",
  "return", "self", "struct", "suberror", "test", "trait", "true", "try",
  "type", "typealias", "using", "while", "with", "lazy", "module", "move",
  "open", "ref", "static", "super", "unsafe", "use", "where", "await",
  "dyn", "abstract", "do", "final", "macro", "override", "typeof", "virtual",
  "yield", "local", "method", "alias", "assert", "recur", "throw", "throws",
  "letrec", "enumview", "proof", "declare", "include", "export", "import",
  "package", "init", "main", "fnalias", "traitalias",
]

///|
/// MoonBit type and constructor names a kept name must avoid, so that a
/// generated type or constructor never shadows one the mapping uses. (The
/// list constructors are not among them: the mapping always writes them
/// qualified, `@list.Empty` and `@list.More`.)
let reserved_upper : Array[String] = [
  "Bool", "Int", "UInt", "Int16", "UInt16", "Int64", "UInt64", "BigInt",
  "Byte", "Bytes", "Char", "String", "Double", "Float", "Unit", "Option",
  "Result", "Array", "FixedArray", "Map", "Set", "Ref", "Error", "Self",
  "List", "Iter", "Iter2", "Json", "Show", "Eq", "Compare", "Hash", "Default",
  "Debug", "Logger", "Some", "None", "Ok", "Err", "Failure",
  "StringView", "ArrayView", "BytesView", "SourceLoc", "ArgsLoc", "Iterator",
]

///|
fn is_alnum(c : Char) -> Bool {
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')
}

///|
/// `s` is `first` followed by alphanumeric segments joined by single
/// underscores: no `__`, no leading or trailing `_`.
fn is_plain(s : String, first : (Char) -> Bool) -> Bool {
  let cs = s.to_array()
  if cs.is_empty() || !first(cs[0]) {
    return false
  }
  for i in 1..<cs.length() {
    let c = cs[i]
    if c == '_' {
      if i == cs.length() - 1 || cs[i + 1] == '_' {
        return false
      }
    } else if !is_alnum(c) {
      return false
    }
  }
  true
}

///|
fn is_lower_start(c : Char) -> Bool {
  c >= 'a' && c <= 'z'
}

///|
fn is_upper_start(c : Char) -> Bool {
  c >= 'A' && c <= 'Z'
}

///|
/// An injective escape into `[A-Za-z0-9_]`: letters and digits stay, `_`
/// is `_u`, `'` is `_q`, anything else is `_x<hex>_`.
fn escape(s : String) -> String {
  let buf = StringBuilder()
  for c in s {
    if is_alnum(c) {
      buf.write_char(c)
    } else if c == '_' {
      buf.write_string("_u")
    } else if c == '\'' {
      buf.write_string("_q")
    } else {
      buf.write_string("_x")
      buf.write_string(c.to_int().to_string(radix=16))
      buf.write_char('_')
    }
  }
  buf.to_string()
}

///|
/// A MoonBit function name for HOL constant `c`.
fn fun_name(c : String) -> String {
  if is_plain(c, is_lower_start) && !keywords.contains(c) {
    c
  } else {
    "c__" + escape(c)
  }
}

///|
/// A MoonBit type name for HOL type constant `t`: capitalised.
fn type_name(t : String) -> String {
  if is_plain(t, is_lower_start) {
    let cs = t.to_array()
    cs[0] = cs[0].to_string().to_upper().to_array()[0]
    let up = String::from_array(cs)
    if !reserved_upper.contains(up) {
      return up
    }
  }
  "T__" + escape(t)
}

///|
/// A MoonBit constructor name for HOL constructor `c`.
fn ctor_name(c : String) -> String {
  if is_plain(c, is_upper_start) && !reserved_upper.contains(c) {
    c
  } else {
    "K__" + escape(c)
  }
}

///|
/// A MoonBit type parameter for HOL type variable `v`; `types` are the
/// generated type names, which it must not shadow.
fn tyvar_name(v : String, types : Array[String]) -> String {
  if is_plain(v, is_upper_start) &&
    !reserved_upper.contains(v) &&
    !types.contains(v) {
    v
  } else {
    "V__" + escape(v)
  }
}

///|
/// The base MoonBit name for HOL variable `v`; `funs` are the generated
/// function names, which it must not shadow.
fn var_base(v : String, funs : Array[String]) -> String {
  if is_plain(v, is_lower_start) && !keywords.contains(v) && !funs.contains(v) {
    v
  } else {
    "v__" + escape(v)
  }
}

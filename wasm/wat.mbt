// WebAssembly's text format, for the listings: a program's code (a list of
// basic instructions, `List[B_e]`) printed one instruction per line, the
// bodies of blocks, loops and ifs indented, as in a .wat file. The text is
// printed from the kernel's term and read back (`code_of_wat`), and
// `wat_of_code` fails unless that gives the same term, so the listing can
// be read instead of the term.
//
// Instructions without a WebAssembly name here (floats, tables,
// ...) are printed in the term syntax after `hol`, and read back as such.

///|
/// Instructions with no immediates: the term syntax's text and
/// WebAssembly's name.
fn plain_instrs() -> Array[(String, String)] {
  let out = [
    ("Unreachable", "unreachable"),
    ("Nop", "nop"),
    ("Drop", "drop"),
    ("Select(NONE)", "select"),
    ("Return", "return"),
    ("Memory_size", "memory.size"),
    ("Memory_grow", "memory.grow"),
    ("Memory_copy", "memory.copy"),
    ("Memory_fill", "memory.fill"),
  ]
  for (op, name) in [
    ("I16x8_extend_low_i8x16_u", "i16x8.extend_low_i8x16_u"),
    ("I16x8_extend_high_i8x16_u", "i16x8.extend_high_i8x16_u"),
    ("I16x8_extadd_pairwise_i8x16_u", "i16x8.extadd_pairwise_i8x16_u"),
    ("I32x4_extadd_pairwise_i16x8_u", "i32x4.extadd_pairwise_i16x8_u"),
  ] {
    out.push(("Unop_vec(" + op + ")", name))
  }
  for (op, name) in [
    ("I16x8_add", "i16x8.add"),
    ("I32x4_add", "i32x4.add"),
    ("I32x4_extmul_low_i16x8_u", "i32x4.extmul_low_i16x8_u"),
    ("I32x4_extmul_high_i16x8_u", "i32x4.extmul_high_i16x8_u"),
  ] {
    out.push(("Binop_vec(" + op + ")", name))
  }
  out.push(("Splat_vec(Svi(I16_8))", "i16x8.splat"))
  out.push(("Splat_vec(Svi(I32_4))", "i32x4.splat"))
  for i in 0..<4 {
    out.push(("Extract_vec(Svi(I32_4), U, \{i})", "i32x4.extract_lane \{i}"))
  }
  let signed = (op : String, name : String) => [
    (op + "(S)", name + "_s"),
    (op + "(U)", name + "_u"),
  ]
  for t in ["i32", "i64"] {
    let tn = "T_" + t
    for u in [("Clz", "clz"), ("Ctz", "ctz"), ("Popcnt", "popcnt")] {
      out.push(("Unop(\{tn}, Unop_i(\{u.0}))", "\{t}.\{u.1}"))
    }
    let extends = if t == "i32" { ["8", "16"] } else { ["8", "16", "32"] }
    for k in extends {
      out.push(("Unop(\{tn}, Extend_s(Tp_i\{k}))", "\{t}.extend\{k}_s"))
    }
    out.push(("Testop(\{tn}, Eqz)", "\{t}.eqz"))
    let binops = [("Add", "add"), ("Sub", "sub"), ("Mul", "mul")] +
      signed("Div", "div") +
      signed("Rem", "rem") +
      [("And", "and"), ("Or", "or"), ("Xor", "xor"), ("Shl", "shl")] +
      signed("Shr", "shr") +
      [("Rotl", "rotl"), ("Rotr", "rotr")]
    for b in binops {
      out.push(("Binop(\{tn}, Binop_i(\{b.0}))", "\{t}.\{b.1}"))
    }
    let relops = [("Eq", "eq"), ("Ne", "ne")] +
      signed("Lt", "lt") +
      signed("Gt", "gt") +
      signed("Le", "le") +
      signed("Ge", "ge")
    for r in relops {
      out.push(("Relop(\{tn}, Relop_i(\{r.0}))", "\{t}.\{r.1}"))
    }
  }
  out
}

///|
/// Instructions with one index: the constructor and WebAssembly's name.
let index_instrs : Array[(String, String)] = [
  ("Local_get", "local.get"),
  ("Local_set", "local.set"),
  ("Local_tee", "local.tee"),
  ("Global_get", "global.get"),
  ("Global_set", "global.set"),
  ("Br", "br"),
  ("Br_if", "br_if"),
  ("Call", "call"),
]

///|
/// Loads and stores: the type and packing as the term syntax writes them,
/// and WebAssembly's name.
let load_instrs : Array[(String, String, String)] = [
  ("T_i32", "NONE", "i32.load"),
  ("T_i64", "NONE", "i64.load"),
  ("T_i32", "SOME((Tp_i8, S))", "i32.load8_s"),
  ("T_i32", "SOME((Tp_i8, U))", "i32.load8_u"),
  ("T_i32", "SOME((Tp_i16, S))", "i32.load16_s"),
  ("T_i32", "SOME((Tp_i16, U))", "i32.load16_u"),
  ("T_i64", "SOME((Tp_i8, S))", "i64.load8_s"),
  ("T_i64", "SOME((Tp_i8, U))", "i64.load8_u"),
  ("T_i64", "SOME((Tp_i16, S))", "i64.load16_s"),
  ("T_i64", "SOME((Tp_i16, U))", "i64.load16_u"),
  ("T_i64", "SOME((Tp_i32, S))", "i64.load32_s"),
  ("T_i64", "SOME((Tp_i32, U))", "i64.load32_u"),
]

///|
let store_instrs : Array[(String, String, String)] = [
  ("T_i32", "NONE", "i32.store"),
  ("T_i64", "NONE", "i64.store"),
  ("T_i32", "SOME(Tp_i8)", "i32.store8"),
  ("T_i32", "SOME(Tp_i16)", "i32.store16"),
  ("T_i64", "SOME(Tp_i8)", "i64.store8"),
  ("T_i64", "SOME(Tp_i16)", "i64.store16"),
  ("T_i64", "SOME(Tp_i32)", "i64.store32"),
]

///|
/// `t` printed in the term syntax.
fn term_text(t : @kernel.Term) -> String raise {
  @term_syntax.print_term(t)
}

///|
/// A numeral's digits.
fn numeral_text(t : @kernel.Term) -> String raise {
  @basics.dest_numeral(t).to_string()
}

///|
/// A block type as WebAssembly writes it after the block's name (with its
/// leading space), if it is one of those.
fn blocktype_wat(tb : @kernel.Term) -> String? {
  let text = term_text(tb) catch { _ => return None }
  match text {
    "Tbv(NONE)" => Some("")
    "Tbv(SOME(T_vec(T_v128)))" => Some(" (result v128)")
    _ => {
      for t in ["i32", "i64", "f32", "f64"] {
        if text == "Tbv(SOME(T_num(T_\{t})))" {
          return Some(" (result \{t})")
        }
      }
      let (h, args) = head_args(tb)
      if h == "Tbf" && args.length() == 1 {
        (try Some(" (type " + numeral_text(args[0]) + ")") catch { _ => None })
      } else {
        None
      }
    }
  }
}

///|
/// The lines of the instruction `t` at depth `depth`, onto `out`.
fn instr_lines(
  t : @kernel.Term,
  depth : Int,
  plain : Map[String, String],
  out : Array[String],
) -> Unit raise {
  let pad = "  ".repeat(depth)
  let (h, args) = head_args(t)
  let line = (s : String) => out.push(pad + s)
  let fallback = () => line("hol " + term_text(t))
  match (h, args.length()) {
    ("Block" | "Loop", 2) =>
      match blocktype_wat(args[0]) {
        Some(bt) => {
          line((if h == "Block" { "block" } else { "loop" }) + bt)
          code_lines(args[1], depth + 1, plain, out)
          line("end")
        }
        None => fallback()
      }
    ("If", 3) =>
      match blocktype_wat(args[0]) {
        Some(bt) => {
          line("if" + bt)
          code_lines(args[1], depth + 1, plain, out)
          if !@basics.dest_list(args[2]).is_empty() {
            line("else")
            code_lines(args[2], depth + 1, plain, out)
          }
          line("end")
        }
        None => fallback()
      }
    (_, 1) if index_instrs.search_by(p => p.0 == h) is Some(k) => {
      // A linked function index may be a program parameter, just as an
      // inlined linker constant may parameterize i32.const.
      let index = if @kernel.is_var(args[0]) {
        @kernel.dest_var(args[0]).0
      } else {
        numeral_text(args[0])
      }
      line(index_instrs[k].1 + " " + index)
    }
    ("EConstNum", 1) => {
      let (c, cargs) = head_args(args[0])
      let (w, wargs) = if cargs.length() == 1 { head_args(cargs[0]) } else { ("", []) }
      match (c, w, wargs.length()) {
        ("ConstInt32", "word", 1) => line("i32.const " + numeral_text(wargs[0]))
        ("ConstInt64", "word", 1) => line("i64.const " + numeral_text(wargs[0]))
        // a word that is not a numeral, in the term syntax
        ("ConstInt32", _, _) if @kernel.is_var(cargs[0]) => line("i32.const " + @kernel.dest_var(cargs[0]).0)
        ("ConstInt64", _, _) if @kernel.is_var(cargs[0]) => line("i64.const " + @kernel.dest_var(cargs[0]).0)
        _ => fallback()
      }
    }
    ("EConstVec", 1) => {
      let v = args[0]
      if head_args(v) is ("ConstVec128", [c]) &&
        head_args(c) is ("mk_v128", [w]) &&
        head_args(w) is ("word", [n]) && @nums.is_numeral(n) {
        let bits = @string.parse_bigint(numeral_text(n))
        if bits.bit_length() > 128 {
          fallback()
        } else {
          let lanes = Array::makei(4, i => {
            let s = (bits >> (32 * i)).to_uint().to_string(radix=16)
            "0x" + "0".repeat(8 - s.length()) + s
          })
          line("v128.const i32x4 " + lanes.join(" "))
        }
      } else {
        fallback()
      }
    }
    ("Load_vec" | "Store_vec", 3) if head_args(args[0]).0 == (if h == "Load_vec" { "Load_128" } else { "Store_128" }) => {
      let op = if h == "Load_vec" { "v128.load" } else { "v128.store" }
      line(op + " offset=" + numeral_text(args[2]) + " align=2**" + numeral_text(args[1]))
    }
    ("Load" | "Store", 4) => {
      let table = if h == "Load" { load_instrs } else { store_instrs }
      let ty = term_text(args[0])
      // NONE alone prints with its type: compare by the constructor
      let pk = match head_args(args[1]) {
        ("NONE", _) => "NONE"
        ("SOME", [x]) => "SOME(" + term_text(x) + ")"
        _ => term_text(args[1])
      }
      match table.search_by(e => e.0 == ty && e.1 == pk) {
        Some(k) => {
          let a = @basics.dest_numeral(args[2]).to_string()
          line(table[k].2 + " offset=" + numeral_text(args[3]) + " align=2**" + a)
        }
        None => fallback()
      }
    }
    _ =>
      match plain.get(term_text(t)) {
        Some(name) => line(name)
        None => fallback()
      }
  }
}

///|
/// The lines of the list of instructions `code` at depth `depth`.
fn code_lines(
  code : @kernel.Term,
  depth : Int,
  plain : Map[String, String],
  out : Array[String],
) -> Unit raise {
  for t in @basics.dest_list(code) {
    instr_lines(t, depth, plain, out)
  }
}

///|
/// `code` (a list of basic instructions) in WebAssembly's text format,
/// one instruction per line, each line after `indent`. Fails unless the
/// text reads back (`code_of_wat`) as `code`.
pub fn wat_of_code(code : @kernel.Term, indent? : String = "") -> String raise {
  let plain : Map[String, String] = Map([])
  for p in plain_instrs() {
    plain[term_text(@term_syntax.parse_term(p.0))] = p.1
  }
  let lines = []
  code_lines(code, 0, plain, lines)
  let text = lines.map(l => indent + l).join("\n")
  let back = code_of_wat(text)
  guard @term_syntax.same_term(back, code) else {
    raise Failure("certimoon/wasm: wat_of_code: the text does not read back as the code:\n" + text)
  }
  text
}

///|
/// The term syntax's text of the instructions in `lines` from `start`, up
/// to an `end` or `else` at this level (or the last line): the texts, and
/// where the reading stopped.
fn read_instrs(lines : Array[String], start : Int) -> (Array[String], Int) raise {
  let plain : Map[String, String] = Map([])
  for p in plain_instrs() {
    plain[p.1] = p.0
  }
  let out = []
  let mut i = start
  while i < lines.length() {
    let line = lines[i]
    if line == "end" || line == "else" {
      break
    }
    let (word, rest) = match line.find(" ") {
      Some(k) => (line[:k].to_owned(), line[k + 1:].to_owned())
      None => (line, "")
    }
    let blocktype = () => match rest {
      "" => "Tbv(NONE)"
      "(result v128)" => "Tbv(SOME(T_vec(T_v128)))"
      _ =>
        if rest.has_prefix("(result ") && rest.has_suffix(")") {
          "Tbv(SOME(T_num(T_" + rest[8:rest.length() - 1].to_owned() + ")))"
        } else if rest.has_prefix("(type ") && rest.has_suffix(")") {
          "Tbf(" + rest[6:rest.length() - 1].to_owned() + ")"
        } else {
          raise Failure("certimoon/wasm: code_of_wat: block type " + rest)
        }
    }
    let list = (xs : Array[String]) => if xs.is_empty() { "NIL" } else { "[" + xs.join(", ") + "]" }
    let expect_end = (k : Int) => if k >= lines.length() || lines[k] != "end" {
      raise Failure("certimoon/wasm: code_of_wat: no end for line " + (start + 1).to_string())
    }
    match word {
      "block" | "loop" => {
        let (body, k) = read_instrs(lines, i + 1)
        expect_end(k)
        let c = if word == "block" { "Block" } else { "Loop" }
        out.push(c + "(" + blocktype() + ", " + list(body) + ")")
        i = k + 1
      }
      "if" => {
        let (then_, k) = read_instrs(lines, i + 1)
        let (else_, k) = if k < lines.length() && lines[k] == "else" {
          read_instrs(lines, k + 1)
        } else {
          ([], k)
        }
        expect_end(k)
        out.push("If(" + blocktype() + ", " + list(then_) + ", " + list(else_) + ")")
        i = k + 1
      }
      "hol" => {
        out.push(rest)
        i = i + 1
      }
      "v128.const" => {
        let n = vector_literal(rest)
        out.push("EConstVec(ConstVec128(mk_v128(word(" + n + "))))")
        i += 1
      }
      "v128.load" | "v128.store" => {
        let op = if word == "v128.load" { "Load_vec(Load_128, " } else { "Store_vec(Store_128, " }
        out.push(op + vector_memarg(rest) + ")")
        i += 1
      }
      "i32.const" | "i64.const" => {
        let c = if word == "i32.const" { "ConstInt32" } else { "ConstInt64" }
        // digits are a numeral's word; anything else is the term itself
        let digits = rest != "" && rest.iter().all(ch => ch >= '0' && ch <= '9')
        out.push("EConstNum(" + c + "(" + (if digits { "word(" + rest + ")" } else { rest }) + "))")
        i = i + 1
      }
      _ => {
        if index_instrs.search_by(p => p.1 == word) is Some(k) {
          out.push(index_instrs[k].0 + "(" + rest + ")")
        } else if load_instrs.search_by(e => e.2 == word) is Some(k) {
          out.push("Load(" + load_instrs[k].0 + ", " + load_instrs[k].1 + ", " + memarg(rest) + ")")
        } else if store_instrs.search_by(e => e.2 == word) is Some(k) {
          out.push("Store(" + store_instrs[k].0 + ", " + store_instrs[k].1 + ", " + memarg(rest) + ")")
        } else if plain.get(line) is Some(t) {
          out.push(t)
        } else {
          raise Failure("certimoon/wasm: code_of_wat: unknown instruction " + line)
        }
        i = i + 1
      }
    }
  }
  (out, i)
}

///|
/// `offset=O align=2**A` as the term syntax's `A, O`.
fn memarg(s : String) -> String raise {
  match s.split(" ").collect() {
    [o, a] if o.has_prefix("offset=") && a.has_prefix("align=2**") =>
      a[9:].to_owned() + ", " + o[7:].to_owned()
    _ => raise Failure("certimoon/wasm: code_of_wat: memory argument " + s)
  }
}

///|
/// The code a text printed by `wat_of_code` stands for (indentation
/// aside).
pub fn code_of_wat(text : String) -> @kernel.Term raise {
  let lines = text.split("\n").map(l => l.trim().to_owned()).filter(l => l != "").collect()
  let (instrs, k) = read_instrs(lines, 0)
  if k != lines.length() {
    raise Failure("certimoon/wasm: code_of_wat: unexpected " + lines[k])
  }
  @term_syntax.parse_term("[" + instrs.join(", ") + "]")
}

///|
/// WAT integer lanes are signed or unsigned spellings of the same bits.
fn vector_literal(rest : String) -> String raise {
  let fields = rest.split(" ").filter(s => !s.is_empty()).collect()
  guard fields.length() > 0 else { raise Failure("missing vector shape") }
  let width = match fields[0] {
    "i8x16" => 8
    "i16x8" => 16
    "i32x4" => 32
    "i64x2" => 64
    _ => raise Failure("unsupported v128.const shape")
  }
  guard fields.length() == 1 + 128 / width else {
    raise Failure("wrong number of lanes in v128.const")
  }
  let limit = 1N << width
  let mut bits = 0N
  for i in 1..<fields.length() {
    let s = fields[i].to_owned().replace_all(old="_", new="")
    let negative = s.has_prefix("-")
    let mag = if negative || s.has_prefix("+") { s[1:] } else { s[:] }
    let n = if mag.has_prefix("0x") {
      @string.parse_bigint(mag[2:], radix=16)
    } else {
      @string.parse_bigint(mag)
    }
    guard n >= 0N && n < limit && (!negative || n <= (limit >> 1)) else {
      raise Failure("v128.const lane out of range")
    }
    let lane = if negative && n != 0N { limit - n } else { n }
    bits = bits + (lane << (width * (i - 1)))
  }
  bits.to_string()
}

///|
/// Accept wasm-tools byte alignments and the listing's explicit exponent.
fn vector_memarg(rest : String) -> String raise {
  let mut offset = "0"
  let mut align = 4
  for f in rest.split(" ") {
    if f.is_empty() {
      continue
    } else if f.has_prefix("offset=") {
      offset = @string.parse_uint(f[7:]).to_string()
    } else if f.has_prefix("align=2**") {
      align = @string.parse_int(f[9:])
    } else if f.has_prefix("align=") {
      align = match f[6:] {
        "1" => 0
        "2" => 1
        "4" => 2
        "8" => 3
        "16" => 4
        _ => raise Failure("invalid vector alignment")
      }
    } else {
      raise Failure("invalid vector memory argument")
    }
  }
  guard align >= 0 && align <= 4 else { raise Failure("invalid vector alignment") }
  "\{align}, \{offset}"
}

///|
/// A function body has a separate local-type list in Func_native. Keep
/// declarations out of the list of executable basic instructions.
pub fn body_of_wat(text : String) -> (@kernel.Term, @kernel.Term) raise {
  let locals = []
  let code = []
  for line in text.split("\n") {
    let line = line.trim()
    if line.is_empty() {
      continue
    }
    if code.is_empty() && line.has_prefix("(local ") && line.has_suffix(")") {
      for name in line[7:line.length()-1].split(" ") {
        match name {
          "" => continue
          "i32" | "i64" | "f32" | "f64" => locals.push("T_num(T_\{name})")
          "v128" => locals.push("T_vec(T_v128)")
          _ => raise Failure("unsupported local type \{name}")
        }
      }
    } else {
      code.push(line.to_owned())
    }
  }
  let types = if locals.is_empty() { "(NIL : List[Valtype])" } else { "[" + locals.join(", ") + "]" }
  (@term_syntax.parse_term(types), code_of_wat(code.join("\n")))
}

///|
/// Print unnamed locals followed by the instructions, and check both
/// parts against the kernel terms.
pub fn wat_of_body(locals : @kernel.Term, code : @kernel.Term) -> String raise {
  let lines = []
  for t in @basics.dest_list(locals) {
    let name = match term_text(t) {
      "T_num(T_i32)" => "i32"
      "T_num(T_i64)" => "i64"
      "T_num(T_f32)" => "f32"
      "T_num(T_f64)" => "f64"
      "T_vec(T_v128)" => "v128"
      _ => raise Failure("unsupported local type " + term_text(t))
    }
    lines.push("(local \{name})")
  }
  lines.push(wat_of_code(code))
  let text = lines.join("\n")
  let (types,ops) = body_of_wat(text)
  guard @term_syntax.same_term(types,locals) && @term_syntax.same_term(ops,code) else {
    raise Failure("function body did not round-trip")
  }
  text
}

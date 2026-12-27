// The listings as data, for a review site (tools/review_site.py): each
// entry with its statement as the listing shows it, the constants its
// statement uses and those it defines, and where in the source it is
// made. `listing_json` here and in package logic write them; their tests
// keep them in __snapshot__/theory.json beside theory.md.

///|
/// The constants of `t`, each once, in the order they first appear.
pub fn term_constants(t : @kernel.Term) -> Array[String] {
  let out : Array[String] = []
  let seen : Set[String] = Set([])
  fn walk(t : @kernel.Term) -> Unit {
    match t {
      Const(n, _) =>
        if !seen.contains(n) {
          seen.insert(n)
          out.push(n)
        }
      Var(_, _) => ()
      Comb(f, x) => {
        walk(f)
        walk(x)
      }
      Abs(_, b) => walk(b)
    }
  }
  walk(t)
  out
}

///|
/// The head constant of `t` applied to arguments, if it is one.
fn head_constant(t : @kernel.Term) -> String? {
  match @basics.strip_comb(t).0 {
    Const(n, _) => Some(n)
    _ => None
  }
}

///|
/// The constants a definition (or program), relation or type definition
/// `th` defines:
/// the head of each equation's left side or of each rule's conclusion, or
/// the abstraction and representation functions of a type. Lemmas and
/// examples define none.
pub fn defined_constants(kind : String, th : @kernel.Thm) -> Array[String] {
  let out : Array[String] = []
  let add = (n : String?) => if n is Some(n) && !out.contains(n) { out.push(n) }
  for c in @basics.conjuncts(@kernel.concl(th)) {
    let body = @basics.strip_forall(c).1
    match kind {
      "definition" | "relation" | "program" => {
        // an equation's left side, or a rule's conclusion
        let head = if @basics.is_eq(body) {
          @kernel.dest_eq(body).0 catch {
            _ => body
          }
        } else if @basics.is_imp(body) {
          @basics.dest_imp(body).1 catch {
            _ => body
          }
        } else {
          body
        }
        add(head_constant(head))
      }
      "type definition" =>
        for n in term_constants(body) {
          if n.has_prefix("mk_") || n.has_prefix("dest_") {
            add(Some(n))
          }
        }
      _ => ()
    }
  }
  out
}

///|
/// One entry as JSON: `kind` ("section" for a heading, whose `name` is the
/// title), `name`, `statement` (as the listing shows it), the constants it
/// `uses` and `defines`, and the `file` and `line` where it is made (from
/// a SourceLoc, `file:line:column-line:column@module`). For a theorem or
/// example, `depends` are the definitions it depends on (`package/name`)
/// and `outside` the constants left, which no entry defines.
pub fn export_entry(
  kind : String,
  name : String,
  statement : String,
  uses : Array[String],
  defines : Array[String],
  loc : String,
  depends~ : Array[String] = [],
  outside~ : Array[String] = [],
  references~ : Array[Reference] = [],
  canonical? : String,
  doc? : String,
) -> @json.Json {
  let (file, line) = match loc.split(":").collect() {
    [file, line, ..] => {
      let mut n = 0
      for c in line {
        guard c is ('0'..<='9') else { break }
        n = n * 10 + (c.to_int() - '0'.to_int())
      }
      (file.to_owned(), n)
    }
    _ => ("", 0)
  }
  let strings = (xs : Array[String]) => {
    @json.Json::array(xs.map(@json.Json::string))
  }
  let fields : Map[String, Json] = Map([
    ("kind", @json.Json::string(kind)),
    ("name", @json.Json::string(name)),
    ("statement", @json.Json::string(statement)),
    ("uses", strings(uses)),
    ("defines", strings(defines)),
    ("file", @json.Json::string(file)),
    ("line", @json.Json::number(line.to_double())),
  ])
  if !depends.is_empty() || !outside.is_empty() {
    fields["depends"] = strings(depends)
    fields["outside"] = strings(outside)
  }
  if !references.is_empty() {
    fields["references"] = @json.Json::array(
      references.map(r => {
        @json.Json::object(
          Map([
            ("start", @json.Json::number(r.start.to_double())),
            ("length", @json.Json::number(r.length.to_double())),
            ("constant", @json.Json::string(r.constant)),
          ]),
        )
      }),
    )
  }
  if canonical is Some(text) && text != statement {
    fields["canonical_statement"] = @json.Json::string(text)
  }
  if doc is Some(text) && text != "" {
    fields["doc"] = @json.Json::string(text)
  }
  @json.Json::object(fields)
}

///|
/// Stream entries of package `pkg` into a JSON object, one entry per line,
/// encoding and stringifying each item incrementally so all `@json.Json`
/// trees do not have to live in memory simultaneously.
pub fn[T] render_json_map(
  pkg : String,
  items : Array[T],
  encode : (T) -> @json.Json raise,
) -> String raise {
  let buf = StringBuilder()
  buf.write_string("{\"package\": ")
  buf.write_string(@json.Json::string(pkg).stringify())
  buf.write_string(", \"entries\": [\n")
  for i, x in items {
    if i > 0 {
      buf.write_string(",\n")
    }
    buf.write_string(encode(x).stringify())
  }
  buf.write_string("\n]}\n")
  buf.to_string()
}

///|
/// The entries of package `pkg` as a JSON object, one entry per line
/// so that a snapshot's diff reads entry by entry.
pub fn render_json(pkg : String, items : Array[@json.Json]) -> String {
  let head = "{\"package\": " +
    @json.Json::string(pkg).stringify() +
    ", \"entries\": [\n"
  let tail = "\n]}\n"
  let n = items.length()
  let lines : Array[String] = Array(capacity=n)
  let mut total = head.length() + tail.length() + (if n > 1 { (n - 1) * 2 } else { 0 })
  for i = 0; i < n; i = i + 1 {
    let s = items[i].stringify()
    items[i] = @json.Json::null()
    total += s.length()
    lines.push(s)
  }
  let buf = StringBuilder(capacity=total)
  buf.write_string(head)
  for i = 0; i < n; i = i + 1 {
    if i > 0 {
      buf.write_string(",\n")
    }
    buf.write_string(lines[i])
    lines[i] = ""
  }
  buf.write_string(tail)
  buf.to_string()
}

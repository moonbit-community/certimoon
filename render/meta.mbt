// Compact line-oriented JSON metadata stored alongside `.holi` theory
// interfaces for packages that generate review listings (`theory.md`,
// `theory.json`, `dependencies.md`). `.holi` persists the HOL kernel state and
// theorem store; this sidecar persists only the presentation metadata (section
// headings, kinds, source locations, doc prose, datatype/record text, and
// currying groups) so fast-loaded theories produce identical listings and
// dependency closures without re-running proofs.

///|
#derive(Eq, Debug)
pub(all) struct MetaEntry {
  kind : String
  name : String
  thm_name : String
  text : String
  defines : Array[String]
  loc : String
  doc : String
}

///|
#derive(Eq, Debug)
pub(all) struct CurrySpec {
  thm_name : String
  groups : Array[Int32]
}

///|
pub fn encode_meta(
  entries : Array[MetaEntry],
  curries? : Array[CurrySpec] = [],
) -> String {
  let lines : Array[String] = []
  for e in entries {
    let fields : Map[String, Json] = Map([
      ("k", Json::string(e.kind)),
      ("n", Json::string(e.name)),
    ])
    if e.thm_name != "" {
      fields["t"] = Json::string(e.thm_name)
    }
    if e.text != "" {
      fields["x"] = Json::string(e.text)
    }
    if !e.defines.is_empty() {
      fields["d"] = Json::array(e.defines.map(Json::string))
    }
    if e.loc != "" {
      fields["l"] = Json::string(e.loc)
    }
    if e.doc != "" {
      fields["o"] = Json::string(e.doc)
    }
    lines.push(Json::object(fields).stringify())
  }
  for c in curries {
    let fields : Map[String, Json] = Map([
      ("c", Json::string(c.thm_name)),
      ("g", Json::array(c.groups.map(n => Json::number(n.to_double())))),
    ])
    lines.push(Json::object(fields).stringify())
  }
  lines.join("\n")
}

///|
fn json_string_field(
  obj : Map[String, Json],
  key : String,
) -> String raise {
  match obj.get(key) {
    None => ""
    Some(String(s)) => s
    Some(_) => raise Failure("render/meta: expected string for " + key)
  }
}

///|
fn json_string_array_field(
  obj : Map[String, Json],
  key : String,
) -> Array[String] raise {
  match obj.get(key) {
    None => []
    Some(Array(xs)) => {
      let out : Array[String] = []
      for x in xs {
        guard x is String(s) else {
          raise Failure("render/meta: expected string element in " + key)
        }
        out.push(s)
      }
      out
    }
    Some(_) => raise Failure("render/meta: expected array for " + key)
  }
}

///|
pub fn decode_meta(
  text : String,
) -> (Array[MetaEntry], Array[CurrySpec]) raise {
  let entries : Array[MetaEntry] = []
  let curries : Array[CurrySpec] = []
  for raw in text.split("\n") {
    let line = raw.to_owned()
    if line == "" {
      continue
    }
    let parsed = @json.parse(line) catch {
      e => raise Failure("render/meta: invalid JSON: " + e.to_string())
    }
    guard parsed is Object(obj) else {
      raise Failure("render/meta: expected JSON object")
    }
    match obj.get("c") {
      Some(String(thm_name)) => {
        guard obj.get("g") is Some(Array(xs)) else {
          raise Failure("render/meta: expected groups array for curry")
        }
        let groups : Array[Int32] = []
        for x in xs {
          guard x is Number(n, ..) else {
            raise Failure("render/meta: expected number in curry groups")
          }
          groups.push(n.to_int())
        }
        curries.push({ thm_name, groups })
      }
      Some(_) => raise Failure("render/meta: expected string for c")
      None =>
        entries.push({
          kind: json_string_field(obj, "k"),
          name: json_string_field(obj, "n"),
          thm_name: json_string_field(obj, "t"),
          text: json_string_field(obj, "x"),
          defines: json_string_array_field(obj, "d"),
          loc: json_string_field(obj, "l"),
          doc: json_string_field(obj, "o"),
        })
    }
  }
  (entries, curries)
}

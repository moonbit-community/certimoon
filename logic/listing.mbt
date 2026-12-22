// The theory as a document: every definition and lemma the package makes,
// in the order it makes them, with the kernel's statement of each.
// logic/logic_test.mbt keeps it in __snapshot__/theory.md.

///|
/// An entry of the listing: a definition, lemma or example, or a section
/// (with its title as `name` and no theorem); with the constants it
/// defines and where in the source it is made.
priv struct Entry {
  kind : String
  name : String
  th : @kernel.Thm?
  text : String
  defines : Array[String]
  loc : String
  doc : String
}

///|
/// What `listing` shows, in order.
let entries : Array[Entry] = []

///|
let curry_rules : Array[@render.Curry] = []

///|
let curry_specs : Array[@render.CurrySpec] = []

///|
fn make_curry(
  th : @kernel.Thm,
  groups : Array[Int32],
) -> @render.Curry raise {
  let first = @basics.conjuncts(@kernel.concl(th)).to_array()[0]
  let lhs = @kernel.dest_eq(@basics.strip_forall(first).1).0
  let head = @basics.strip_comb(lhs).0
  @render.Curry::new(head, groups~)
}

///|
fn register_curry(
  thm_name : String,
  th : @kernel.Thm,
  groups : Array[Int32],
) -> Unit raise {
  curry_rules.push(make_curry(th, groups))
  curry_specs.push({ thm_name, groups })
}

///|
fn export_meta_for(
  view : Array[Entry],
  specs : Array[@render.CurrySpec],
) -> String {
  @render.encode_meta(
    view.map(e => {
      kind: e.kind,
      name: e.name,
      thm_name: match e.th {
        Some(_) => e.name
        None => ""
      },
      text: e.text,
      defines: e.defines,
      loc: e.loc,
      doc: e.doc,
    }),
    curries=specs,
  )
}

///|
fn export_meta() -> String {
  export_meta_for(entries, curry_specs)
}

///|
fn restore_meta_into(
  store : @theory.Store,
  text : String,
  out_entries : Array[Entry],
  out_curries : Array[@render.Curry],
  out_specs : Array[@render.CurrySpec],
) -> Unit raise {
  for entry in store.iter() {
    let (name, th) = entry
    if thms.contains(name) {
      abort("certimoon/logic: " + name + " recorded twice")
    }
    thms[name] = th
  }
  let (meta_entries, meta_curries) = @render.decode_meta(text)
  for m in meta_entries {
    let th = if m.thm_name == "" { None } else { Some(store.get(m.thm_name)) }
    if m.kind == "program" && th is Some(prog) {
      programs.push(prog)
    }
    out_entries.push({
      kind: m.kind,
      name: m.name,
      th,
      text: m.text,
      defines: m.defines,
      loc: m.loc,
      doc: m.doc,
    })
  }
  for c in meta_curries {
    out_curries.push(make_curry(store.get(c.thm_name), c.groups))
    out_specs.push(c)
  }
}

///|
/// A heading for the entries that follow.
pub fn section(title : String) -> Unit {
  time_section(title)
  entries.push({
    kind: "section",
    name: title,
    th: None,
    text: "",
    defines: [],
    loc: "",
    doc: "",
  })
}

///|
/// The logic's types, as the term syntax prints them (after the word
/// types are shortened), and short names for them, longest first.
let type_names : Array[(String, String)] = [
  (
    "(List[Value], List[Value], List[Value], Num, (Num) -> Option[Byte]) -> Bool",
    "SAssn",
  ),
  ("(List[Value], List[Value], Num, (Num) -> Option[Byte]) -> Bool", "FProp"),
  ("(Num, FProp, FProp) -> Bool", "Specs"),
  ("(List[Value], Num, (Num) -> Option[Byte]) -> Bool", "GProp"),
  ("(Wstore, Wframe, List[Value]) -> Bool", "Assn"),
  ("((Num) -> Option[Byte]) -> Bool", "HProp"),
  ("(Num) -> Option[Byte]", "Heap"),
  ("(Limit_t, List[Byte])", "Mem"),
  ("List[(Tab_t, List[V_ref])]", "Tabs"),
]

///|
/// `s` with the long types written by their short names.
fn abbreviate(s : String) -> String {
  let mut text = @wasm.abbreviate_types(s)
  for p in type_names {
    text = text.replace_all(old=p.0, new=p.1)
  }
  text
}

///|
/// `th`'s statement, laid out, with the long types written by their short
/// names.
fn statement(
  th : @kernel.Thm,
  curries~ : Array[@render.Curry] = curry_rules,
  bind_frees~ : Bool = false,
) -> @render.Statement raise {
  let t = @kernel.concl(th)
  @render.statement(
    t,
    abbreviate~,
    infixes=listing_infixes() + @wasm.word_infixes(t),
    atoms=@wasm.word_literals(t),
    curries~,
    bind_frees~,
  )
}

///|
let infix_rules : Ref[Array[@render.Infix]?] = Ref::{ val: None, }

///|
fn listing_infixes() -> Array[@render.Infix] raise {
  if infix_rules.val is Some(rules) {
    return rules
  }
  let rules = [
    @render.Infix::new(
      @kernel.mk_const("star", @list.List([])),
      symbol="*",
      precedence=60,
      associativity=Right,
    ),
  ]
  infix_rules.val = Some(rules)
  rules
}

///|
/// An entry's statement as the listing shows it: a program's code in
/// WebAssembly's text format (`@wasm.wat_of_code`, which checks that the
/// text reads back as the code), anything else laid out.
fn entry_rendering(
  e : Entry,
  curries~ : Array[@render.Curry] = curry_rules,
) -> @render.Statement raise {
  match e.th {
    Some(th) if e.kind == "program" => {
      let (name, code) = @kernel.dest_eq(
        @basics.strip_forall(@kernel.concl(th)).1,
      )
      @render.Statement::plain(
        abbreviate(show(name)) + " ==\n" + @wasm.wat_of_code(code, indent="  "),
      )
    }
    Some(th) => statement(th, curries~, bind_frees=e.kind == "definition")
    None => @render.Statement::plain(e.text)
  }
}

///|
fn entry_statement(
  e : Entry,
  curries~ : Array[@render.Curry] = curry_rules,
) -> String raise {
  entry_rendering(e, curries~).text
}

///|
/// What package `logic` defines and proves, in order, as Markdown.
pub fn listing() -> String raise {
  load()
  listing_for(entries, "logic", "A separation logic for WasmCert", curry_rules)
}

///|
/// What package `logic` defines and proves, as data for a review site
/// (see `@render.export_entry`).
pub fn listing_json() -> String raise {
  load()
  json_for(entries, "logic", all_definitions(), curry_rules)
}

///|
/// The entries of both packages that define constants, in listing order
/// (wasm's first): (package, name, constants defined, constants used).
fn all_definitions() -> Array[(String, String, Array[String], Array[String])] raise {
  let out = @wasm.definitions().map(d => ("wasm", d.0, d.1, d.2))
  append_definitions(out, "logic", entries)
  out
}

///|
fn append_definitions(
  out : Array[(String, String, Array[String], Array[String])],
  pkg : String,
  view : Array[Entry],
) -> Unit {
  for e in view {
    if !e.defines.is_empty() {
      let uses = match e.th {
        Some(th) => @render.term_constants(@kernel.concl(th))
        None => []
      }
      out.push((pkg, e.name, e.defines, uses))
    }
  }
}

///|
/// What a statement using the constants `uses` depends on: the entries
/// that define them, and those that define the constants of those
/// entries' statements, and so on (package, name), in listing order; and
/// the constants left, which no entry of either package defines
/// (hol_light's), sorted.
pub fn depends_on(
  uses : Array[String],
) -> (Array[(String, String)], Array[String]) raise {
  load()
  @render.depends_on(uses, all_definitions())
}

///|
/// What each closed theorem depends on, as Markdown: every definition, by
/// package, and the constants of hol_light it uses; and for each example
/// (a triple), how many definitions. A change to what a theorem trusts
/// shows in this file's diff.
pub fn dependencies() -> String raise {
  load()
  dependencies_for(entries, "logic", all_definitions())
}

///|
fn listing_for(
  view : Array[Entry],
  pkg : String,
  title : String,
  curries : Array[@render.Curry],
) -> String raise {
  let items = view.map(fn(e) raise {
    (e.kind, e.name, entry_statement(e, curries~))
  })
  let docs = view.map(e => e.doc)
  @render.render_listing(
    title,
    "What package `\{pkg}` defines and proves, in order, with the kernel's statement of each (every lemma is a theorem: loading the package proves it). Generated by `\{pkg}/\{pkg}_test.mbt`; run `moon test --update` to refresh it.\n\nTypes are abbreviated: `Byte`, `W32`, `W64` are words of 8, 32, 64 bits; `Heap` is `(Num) -> Option[Byte]` (what each address holds); `HProp` is a heap assertion `(Heap) -> Bool`; `Mem` is a WasmCert memory `(Limit_t, List[Byte])`; `Assn` is `(Wstore, Wframe, List[Value]) -> Bool` (an assertion on store, frame and value stack); `SAssn` is `(List[Value], List[Value], List[Value], Num, Heap) -> Bool` (on the value stack, the locals, the globals, the memory's length in bytes and the memory as a heap); `GProp` is `(List[Value], Num, Heap) -> Bool` (on the globals, the memory's length and the heap, the `R` of an exact state `st(v, l, R)`); `FProp` is `(List[Value], List[Value], Num, Heap) -> Bool` (on a list of values, the globals, the memory's length and the heap: a function's precondition or postcondition, on its arguments or results, or a loop's invariant, on the locals); `Specs` is `(Num, FProp, FProp) -> Bool` (a set of function specs: which function, its precondition and its postcondition); `Tabs` is `List[(Tab_t, List[V_ref])]` (a store's tables, each its type and its entries).\n\nA program (`program`) is a constant defined as a list of instructions; its entry shows the list in WebAssembly's text format, one instruction per line, printed from the kernel's definition and checked to read back as it (wasm/wat.mbt). An instruction it has no name for is written in the term syntax after `hol`.\n\n" +
    @render.layout_note,
    items,
    docs~,
  )
}

///|
fn json_for(
  view : Array[Entry],
  pkg : String,
  defs : Array[(String, String, Array[String], Array[String])],
  curries : Array[@render.Curry],
) -> String raise {
  @render.render_json(
    pkg,
    view.map(fn(e) raise {
      let rendered = entry_rendering(e, curries~)
      let text = rendered.text
      let uses = match e.th {
        Some(th) => @render.term_constants(@kernel.concl(th))
        None => []
      }
      if e.kind == "theorem" || e.kind == "example" {
        let (deps, outside) = @render.depends_on(uses, defs)
        let depends = deps.map(d => d.0 + "/" + d.1)
        @render.export_entry(
          e.kind,
          e.name,
          text,
          uses,
          e.defines,
          e.loc,
          depends~,
          outside~,
          references=rendered.references,
          canonical=rendered.canonical,
          doc=e.doc,
        )
      } else {
        @render.export_entry(
          e.kind,
          e.name,
          text,
          uses,
          e.defines,
          e.loc,
          references=rendered.references,
          canonical=rendered.canonical,
          doc=e.doc,
        )
      }
    }),
  )
}

///|
fn dependencies_for(
  view : Array[Entry],
  pkg : String,
  defs : Array[(String, String, Array[String], Array[String])],
) -> String {
  // Use one set of columns for the whole document. Only include parent
  // packages reached by a theorem or example, in definition order.
  let theorems = []
  let examples = []
  let contributors : Set[String] = Set([])
  // A datatype defines one family of constructors. Keep the declaration
  // count and include its constructor names on the same audit line.
  let declarations : Map[(String, String), String] = Map([])
  for e in view {
    if e.kind == "datatype" {
      declarations[(pkg, e.name)] = e.name + " (" + e.defines.join(", ") + ")"
    }
  }
  for e in view {
    guard (e.kind == "theorem" || e.kind == "example") && e.th is Some(th) else {
      continue
    }
    let (deps, outside) = @render.depends_on(
      @render.term_constants(@kernel.concl(th)),
      defs,
    )
    for (p, _) in deps {
      contributors.insert(p)
    }
    if e.kind == "theorem" {
      theorems.push((e.name, deps, outside))
    } else {
      examples.push((e.name, deps))
    }
  }
  let packages = ["wasm", "logic"]
  for (p, _, _, _) in defs {
    if contributors.contains(p) && !packages.contains(p) {
      packages.push(p)
    }
  }
  if !packages.contains(pkg) {
    packages.push(pkg)
  }
  // The original report lists wasm first in totals and logic first in sections.
  let sections = packages.copy()
  sections.swap(0, 1)
  let buf = StringBuilder()
  buf.write_string(
    "# What each theorem depends on\n\nTo trust a theorem, a reviewer reads its statement and the definitions it depends on: those defining the constants of its statement, and those defining the constants of theirs, through package logic and into package wasm, until only hol_light's constants are left. The proofs need no reading: the kernel checks them, and these packages add no axioms. Generated by `\{pkg}/\{pkg}_test.mbt`; run `moon test --update` to refresh it.\n",
  )
  let summary = (deps : Array[(String, String)]) => {
    "\{deps.length()} definitions: " +
    packages
    .map(p => "\{deps.filter(d => d.0 == p).length()} in \{p}")
    .join(", ")
  }
  for (name, deps, outside) in theorems {
    buf.write_string("\n## Theorem `\{name}`\n\n\{summary(deps)}.\n")
    for pkg in sections {
      let names = deps.filter(d => d.0 == pkg).map(d => declarations.get(d).unwrap_or(d.1))
      buf.write_string(
        "\n### From \{pkg} (\{names.length()})\n\n```\n" +
        names.join("\n") +
        "\n```\n",
      )
    }
    buf.write_string(
      "\n### From hol_light (\{outside.length()} constants)\n\n```\n" +
      outside.join("\n") +
      "\n```\n",
    )
  }
  buf.write_string(
    "\n## Examples\n\nTriples of verified programs, with what their statements depend on.\n\n| Example | Definitions | " +
    packages.map(p => "In " + p).join(" | ") +
    " |\n|---|---|" +
    packages.map(_ => "---|").join("") +
    "\n",
  )
  for (name, deps) in examples {
    buf.write_string(
      "| `\{name}` | \{deps.length()} | " +
      packages
      .map(p => deps.filter(d => d.0 == p).length().to_string())
      .join(" | ") +
      " |\n",
    )
  }
  buf.to_string()
}

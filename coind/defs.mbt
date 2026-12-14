// The theorem table and the listing, as in package logic (logic/defs.mbt,
// logic/listing.mbt): every definition and lemma is recorded under a
// name, read back with `thm`; those load() makes are the theory listing.

///|
let store : @theory.Store = @theory.store("Coinduction")

///|
let interface_matches : Ref[Bool?] = Ref::{ val: None }

///|
/// A definition or lemma of the examples, by name.
pub fn thm(name : String) -> @kernel.Thm {
  load()
  match store.get_opt(name) {
    Some(th) => th
    None => abort("certimoon/coind: no theorem " + name)
  }
}

///|
/// The names `thm` knows, in no particular order.
pub fn names() -> Array[String] {
  load()
  store.iter().map(e => e.0).collect()
}

///|
/// An entry of the listing: a relation or lemma, or a section (with its
/// title as `name` and no theorem).
priv struct Entry {
  kind : String
  name : String
  thm_name : String
  th : @kernel.Thm?
  doc : String
}

///|
let entries : Array[Entry] = []

///|
/// Records `th` as `name`, for `thm` (a name can be recorded once); while
/// load() runs, also in the listing as `kind` ("relation" or "lemma").
fn record(
  name : String,
  th : @kernel.Thm,
  kind~ : String = "lemma",
  doc~ : String = "",
) -> Unit {
  if store.get_opt(name) is Some(_) {
    abort("certimoon/coind: " + name + " recorded twice")
  }
  store.set(name, th)
  if in_load.val {
    entries.push({ kind, name, thm_name: name, th: Some(th), doc })
  }
}

///|
/// A heading for the entries that follow.
fn section(title : String) -> Unit {
  entries.push({ kind: "section", name: title, thm_name: "", th: None, doc: "" })
}

///|
fn export_meta() -> String {
  @render.encode_meta(
    entries.map(e => {
      kind: e.kind,
      name: e.name,
      thm_name: e.thm_name,
      text: "",
      defines: [],
      loc: "",
      doc: e.doc,
    }),
  )
}

///|
fn restore_meta(text : String) -> Unit raise {
  let (meta_entries, _) = @render.decode_meta(text)
  for m in meta_entries {
    let th = if m.thm_name == "" { None } else { Some(store.get(m.thm_name)) }
    entries.push({
      kind: m.kind,
      name: m.name,
      thm_name: m.thm_name,
      th,
      doc: m.doc,
    })
  }
}

///|
/// The term `s`, in hol_light's term syntax.
pub fn tm(s : String) -> @kernel.Term raise {
  @term_syntax.parse_term(s)
}

///|
/// The relations `rels` (name, type) defined coinductively by `rules`, in
/// the term syntax (each `H → R(ts)` or `R(ts)`); `params` (name, type)
/// are fixed parameters, which each relation takes first. As in package
/// wasm's `inductive`, each rule is quantified over its other free
/// variables. The rules, coinduction and cases theorems
/// (`new_coinductive_definition`) are recorded as `name_rules`,
/// `name_coinduct` and `name_cases`, and returned.
pub fn coinductive_def(
  name : String,
  rels : Array[(String, String)],
  rules : Array[String],
  params~ : Array[(String, String)] = [],
  doc~ : String = "",
) -> (@kernel.Thm, @kernel.Thm, @kernel.Thm) raise {
  let binders = (rels + params).map(r => "(\{r.0} : \{r.1}) => ").join("")
  let clauses = []
  for i, r in rules {
    let parsed = tm(binders + "(" + r + ")") catch {
      e =>
        raise Failure(
          "certimoon/coind: " + name + " rule " + i.to_string() + ": " + e.to_string(),
        )
    }
    let (fixed, body) = @basics.strip_abs(parsed)
    let fvs = @kernel.frees(body).filter(v => !fixed.iter().any(w => w == v))
    clauses.push(@bool.list_mk_forall(fvs, body))
  }
  let spec = @bool.list_mk_conj(@list.List(clauses))
  let (rules, coinduct, cases) = new_coinductive_definition(spec) catch {
    e => raise Failure("certimoon/coind: defining " + name + ": " + e.to_string())
  }
  record(name + "_rules", rules, kind="relation", doc~)
  record(name + "_coinduct", coinduct)
  record(name + "_cases", cases)
  (rules, coinduct, cases)
}

///|
/// A lemma proved by `tac`, recorded as `name`.
fn lemma(
  name : String,
  stmt : String,
  tac : @tactics.Tactic,
  doc~ : String = "",
) -> @kernel.Thm raise {
  let th = @tactics.prove(tm(stmt), tac) catch {
    e => raise Failure("certimoon/coind: proving " + name + ": " + e.to_string())
  }
  record(name, th, doc~)
  th
}

///|
/// The tactics in order, each on every goal the one before leaves.
fn seq(tacs : Array[@tactics.Tactic]) -> @tactics.Tactic {
  @tactics.every(@list.List(tacs))
}

///|
fn ths(xs : Array[@kernel.Thm]) -> @list.List[@kernel.Thm] {
  @list.List(xs)
}

///|
/// What load() defines and proves, in order, as Markdown.
pub fn listing() -> String {
  load()
  let items = entries.map(fn(e) {
    let text = match e.th {
      Some(th) => @render.statement(@kernel.concl(th)).text
      None => ""
    }
    (e.kind, e.name, text)
  })
  @render.render_listing(
    "Coinductive definitions",
    "What package `coind` defines and proves, in order, with the kernel's statement of each (every lemma is a theorem: loading the package proves it). These are the examples and tests of `new_coinductive_definition`; a package that only uses the tool does not load them. Generated by `coind/coind_test.mbt`; run `moon test --update` to refresh it.\n\n" +
    @render.layout_note,
    items,
    docs=entries.map(e => e.doc),
  )
}

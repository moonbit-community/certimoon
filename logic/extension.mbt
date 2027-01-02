// A client package can prove theories with the same logic tactics while
// keeping its listing and review snapshots separate from the core theory.

///|
struct Extension {
  pkg : String
  title : String
  store : @theory.Store
  entries : Array[Entry]
  curries : Array[@render.Curry]
  curry_specs : Array[@render.CurrySpec]
  interface_matches : Bool?
}

///|
/// Successful loads in insertion order. Keep these separate from the core
/// listing, whose definitions must be independent of its clients.
let loaded_extensions : Map[String, Array[Entry]] = Map([])

///|
/// Prove (or fast-load) a client theory and capture its listing. The kernel
/// and named theorem/program registries are shared, so existing proof tactics
/// work across packages. Core listings stay independent of loaded extensions.
/// Like loading the core theory, a failed proof cannot roll back the kernel.
pub fn extend_theory(
  pkg : String,
  build : () -> Unit raise,
  title~ : String = pkg,
  meta~ : String = "",
  expected_interface~ : String = "",
) -> Extension raise {
  load()
  if in_load.val {
    raise Failure("cannot nest a theory extension")
  }
  let store = @theory.store(pkg)
  if @theory.fast_load.val && meta != "" {
    let ext_entries : Array[Entry] = []
    let ext_curries : Array[@render.Curry] = []
    let ext_specs : Array[@render.CurrySpec] = []
    if store.try_fast_load(() => restore_meta_into(
        store,
        meta,
        ext_entries,
        ext_curries,
        ext_specs,
      )) {
      loaded_extensions[pkg] = ext_entries
      return {
        pkg,
        title,
        store,
        entries: ext_entries,
        curries: ext_curries,
        curry_specs: ext_specs,
        interface_matches: None,
      }
    }
  }
  let start = entries.length()
  let curry_start = curry_rules.length()
  let spec_start = curry_specs.length()
  let prev_store = active_store.val
  let ext_entries : Array[Entry] = []
  let ext_curries : Array[@render.Curry] = []
  let ext_specs : Array[@render.CurrySpec] = []
  store.mark_proof_start()
  @theory.begin_theory(pkg)
  active_store.val = store
  in_load.val = true
  {
    defer {
      in_load.val = false
      active_store.val = prev_store
      while entries.length() > start {
        ignore(entries.pop())
      }
      while curry_rules.length() > curry_start {
        ignore(curry_rules.pop())
      }
      while curry_specs.length() > spec_start {
        ignore(curry_specs.pop())
      }
      @theory.end_theory()
    }
    build()
    for e in entries[start:] {
      ext_entries.push(e)
    }
    for c in curry_rules[curry_start:] {
      ext_curries.push(c)
    }
    for s in curry_specs[spec_start:] {
      ext_specs.push(s)
    }
  }
  store.mark_proof_end()
  let interface_matches = if @theory.fast_load.val &&
    expected_interface != "" &&
    @theory.has_interface(pkg) {
    Some(store.export_interface() == expected_interface)
  } else {
    None
  }
  loaded_extensions[pkg] = ext_entries
  {
    pkg,
    title,
    store,
    entries: ext_entries,
    curries: ext_curries,
    curry_specs: ext_specs,
    interface_matches,
  }
}

///|
pub fn Extension::export_interface(self : Extension) -> String {
  self.store.export_interface()
}

///|
pub fn Extension::export_meta(self : Extension) -> String {
  export_meta_for(self.entries, self.curry_specs)
}

///|
pub fn Extension::check_interface(
  self : Extension,
  expected_meta : String,
  expected_interface~ : String = "",
) -> Unit raise {
  let matches = match self.interface_matches {
    Some(result) => result
    None =>
      expected_interface != "" &&
      @theory.has_interface(self.pkg) &&
      self.store.export_interface() == expected_interface
  }
  if !matches || self.export_meta() != expected_meta {
    raise Failure(
      self.pkg +
      " interface is out of date. Run python3 tools/gen_interface.py " +
      self.pkg,
    )
  }
}

///|
pub fn Extension::names(self : Extension) -> Array[String] {
  self.entries.filter(e => e.th is Some(_)).map(e => e.name)
}

///|
pub fn Extension::listing(self : Extension) -> String raise {
  listing_for(
    self.entries,
    self.pkg,
    self.title,
    curry_rules + self.curries,
  )
}

///|
fn Extension::definitions(
  self : Extension,
) -> Array[(String, String, Array[String], Array[String])] raise {
  let out = all_definitions()
  // Stop at this package so loading a later client cannot change its audit.
  for pkg, view in loaded_extensions {
    if pkg == self.pkg {
      break
    }
    append_definitions(out, pkg, view)
  }
  append_definitions(out, self.pkg, self.entries)
  out
}

///|
pub fn Extension::listing_json(self : Extension) -> String raise {
  json_for(
    self.entries,
    self.pkg,
    self.definitions(),
    curry_rules + self.curries,
  )
}

///|
pub fn Extension::dependencies(self : Extension) -> String raise {
  dependencies_for(self.entries, self.pkg, self.definitions())
}

///|
/// Define a monomorphic HOL datatype. As in WasmCert, the type syntax
/// capitalizes the first letter of the kernel name. Record the constructors
/// as one declaration, plus the two derived principles as named theorems.
#callsite(autofill(loc))
pub fn datatype(
  name : String,
  ctors : Array[(String, Array[String])],
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  if name.is_empty() || ctors.is_empty() {
    raise Failure("datatype requires a name and at least one constructor")
  }
  let chars = name.to_array()
  let self = chars[0].to_string().to_upper() + String::from_array(chars[1:])
  for (ctor, args) in ctors {
    for arg in args {
      for v in @kernel.tyvars(@term_syntax.parse_type(arg)) {
        if !(v is Tyvar(n) && n == self) {
          raise Failure(
            "datatype " + name + ", " + ctor + ": unknown type in " + arg,
          )
        }
      }
    }
  }
  let alts = ctors.map(c => {
    if c.1.is_empty() {
      c.0
    } else {
      c.0 + "(" + c.1.join(", ") + ")"
    }
  })
  let (induct, recursion) = @ind_types.define_type(
    "enum " + self + " { " + alts.join("; ") + " }",
  )
  if in_load.val {
    entries.push({
      kind: "datatype",
      name: self,
      th: None,
      text: abbreviate(alts.join(" | ")),
      defines: ctors.map(c => c.0),
      loc: loc.to_string(),
      doc,
    })
  }
  record(name + "_induct", induct, loc~)
  record(name + "_recursion", recursion, loc~)
}

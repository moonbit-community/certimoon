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
/// Prove (or fast-load) a client theory and capture its listing. The kernel
/// and named theorem/program registries are shared, so existing proof tactics
/// work across packages. Core listings stay independent of loaded extensions.
/// Like loading the core theory, a failed proof cannot roll back the kernel.
pub fn extend_theory(
  pkg : String,
  build : () -> Unit raise,
  title~ : String = pkg,
  meta~ : String = "",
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
    @theory.lookup_interface(pkg) is Some(expected) {
    Some(store.export_interface() == expected)
  } else {
    None
  }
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
) -> Unit raise {
  let matches = match self.interface_matches {
    Some(result) => result
    None =>
      @theory.lookup_interface(self.pkg) == Some(self.store.export_interface())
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
  for e in self.entries {
    if !e.defines.is_empty() && e.th is Some(th) {
      out.push(
        (self.pkg, e.name, e.defines, @wasm.term_constants(@kernel.concl(th))),
      )
    }
  }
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

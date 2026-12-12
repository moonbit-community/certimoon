// A CompCert package owns a HOL store and an ordered catalogue. The .holi
// format stores theorems, including auxiliary ones absent from listing().
// The companion index keeps only listing kinds and names, plus parser aliases.

///|
pub struct Theory {
  store : @theory.Store
  priv entries : Array[(String, String)]
  priv aliases : Array[(String, String)]
}

///|
pub fn Theory::new(name : String) -> Theory {
  { store: @theory.store(name), entries: [], aliases: [] }
}

///|
/// Record the order and kind of displayed declarations, including constants.
pub fn Theory::list_entry(self : Theory, kind : String, name : String) -> Unit {
  self.entries.push((kind, name))
}

///|
pub fn Theory::listing(self : Theory, show : (@kernel.Term) -> String) -> String {
  let buf = StringBuilder()
  for entry in self.entries {
    let (kind, name) = entry
    let text = if kind == "constant" {
      let ty = @term_syntax.print_type(@kernel.get_const_type(name)) catch {
        e => abort("cannot list " + name + ": " + e.to_string())
      }
      name + " : " + ty
    } else {
      show(@kernel.concl(self.store.get(name)))
    }
    buf.write_string(kind + " " + name + ": " + text + "\n")
  }
  buf.to_string()
}

///|
pub fn Theory::index(self : Theory) -> String {
  let rows = self.entries.map(e => e.0 + " " + e.1)
  for binding in self.aliases {
    rows.push("alias " + binding.0 + " " + binding.1)
  }
  rows.join("\n")
}

///|
fn Theory::restore(self : Theory, index : String) -> Unit raise {
  for line in index.split("\n") {
    match line.split(" ").collect() {
      ["alias", name, .. expansion] => {
        let ty = @term_syntax.parse_type(expansion.map(x => x.to_owned()).join(" "))
        @preterm.new_type_abbrev(name.to_owned(), ty)
      }
      [kind, name] => self.list_entry(kind.to_owned(), name.to_owned())
      _ => raise Failure("invalid interface index for " + self.store.theory())
    }
  }
}

///|
/// Dependencies are already loaded. A conditional session needs every
/// declaration and proof closure, even if an interface is available.
pub fn Theory::load(
  self : Theory,
  index : String,
  prove : () -> Unit raise,
) -> Unit raise {
  let store = self.store
  if @theory.fast_load.val && !@decl.active() &&
    store.try_fast_load(() => self.restore(index)) {
    return
  }
  let previous = @preterm.type_abbrevs()
  store.mark_proof_start()
  @theory.begin_theory(store.theory())
  {
    defer @theory.end_theory()
    prove()
  }
  if !@decl.active() {
    // print_type expands abbreviations, so aliases can be restored in
    // any order, even if one was originally defined in terms of another.
    for binding in @preterm.type_abbrevs() {
      if !previous.iter().any(old => old == binding) {
        self.aliases.push((binding.0, @term_syntax.print_type(binding.1)))
      }
    }
    store.mark_proof_end()
  }
}

///|
pub fn Theory::check(
  self : Theory,
  index : String,
  load : () -> Unit,
) -> Unit raise {
  let name = self.store.theory()
  if @decl.started() || @kernel.trusted_theories().any(t => t == name) {
    raise Failure(name + ": checking an interface requires a fresh process")
  }
  @theory.force_prove(name)
  load()
  if @theory.lookup_interface(name) != Some(self.store.export_interface()) ||
    self.index() != index {
    raise Failure(name + " interface is out of date. Run python3 tools/gen_interface.py --all")
  }
}

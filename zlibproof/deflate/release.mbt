// Independent statements for the release audit. This file does not
// inspect proof conclusions, specialize theorems or call the proof's
// statement builders. All 46 `#hol.wat` source inline-WAT roots are
// built directly via `@quote` and `@wasm.WasmFunc::code_term()`.

///|
pub fn release_roots() -> Map[String, @kernel.Term] raise {
  let roots = Map([])
  add_source_release_roots(roots)
  roots
}

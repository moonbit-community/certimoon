// TLSF's checks: `check NAME`, `check [--keep-going] --all`, `list` and
// `verify`, all printing JSON lines (package decl's command line).

///|
fn main {
  if @env.get_env_var("WASMCERT_PROOF_TRACE") == Some("1") {
    @logic.set_trace(true)
  }
  @decl.run_cli(
    @env.args(),
    [@allocator.build],
    @allocator.verify,
    command="tlsf",
  )
}

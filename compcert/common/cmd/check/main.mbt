// Checks of the CompCert lib/ port: `check NAME`, `check [--keep-going]
// --all`, `list` and `verify`, all printing JSON lines (package decl's
// command line).

///|
fn main {
  @decl.run_cli(@env.args(), [@lib.build], @lib.verify, command="compcert-lib")
}

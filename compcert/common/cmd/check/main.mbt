// Checks of the CompCert lib/, common/ and cminor/ ports: `check NAME`,
// `check [--keep-going] --all`, `list` and `verify`, all printing JSON
// lines (package decl's command line).

///|
fn main {
  @decl.run_cli(@env.args(), [@cminor.build], @cminor.verify, command="compcert-common")
}

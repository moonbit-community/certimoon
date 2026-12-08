// Checks of the CompCert lib/, common/, cminor/ and cfrontend/ ports: `check NAME`,
// `check [--keep-going] --all`, `list` and `verify`, all printing JSON
// lines (package decl's command line).

///|
fn main {
  @decl.run_cli(@env.args(), [@cfrontend.build], @cfrontend.verify, command="compcert-common")
}

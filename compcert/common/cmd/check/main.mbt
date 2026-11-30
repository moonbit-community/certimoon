// Checks of the CompCert lib/ and common/ ports: `check NAME`,
// `check [--keep-going] --all`, `list` and `verify`, all printing JSON
// lines (package decl's command line).

///|
fn main {
  @decl.run_cli(@env.args(), [@lib.build, @common.build], @common.verify, command="compcert-common")
}

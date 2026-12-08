// Run the same conditional checks and full replay as compcert/common,
// including the LGPL declarations used by the backend.

///|
fn main {
  @decl.run_cli(@env.args(), [@backend.build], @backend.verify, command="compcert-backend")
}

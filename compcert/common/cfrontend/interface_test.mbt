///|
/// Prove this package in the black-box suite. Dependencies may fast-load.
fn init {
  @theory.force_prove("CompCert/cfrontend")
}

///|
test "checked-in interface matches a fresh proof" {
  @cfrontend.check_interface()
}

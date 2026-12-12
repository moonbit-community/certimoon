///|
/// Prove this package in the black-box suite. Dependencies may fast-load.
fn init {
  @theory.force_prove("CompCert/common")
}

///|
test "checked-in interface matches a fresh proof" {
  @common.check_interface()
}

///|
/// Prove this package in the black-box suite. Dependencies may fast-load.
fn init {
  @theory.force_prove("CompCert/lib")
}

///|
test "checked-in interface matches a fresh proof" {
  @lib.check_interface()
}

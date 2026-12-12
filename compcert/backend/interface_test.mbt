///|
/// Prove this package in the black-box suite. Dependencies may fast-load.
fn init {
  @theory.force_prove("CompCert/backend")
}

///|
test "checked-in interface matches a fresh proof" {
  @compcert_backend.check_interface()
}

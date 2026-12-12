///|
/// Prove this package in the black-box suite. Dependencies may fast-load.
fn init {
  @theory.force_prove("tlsf")
}

///|
test "checked-in interface matches a fresh proof" {
  @tlsf.check_interface()
}

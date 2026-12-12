///|
/// Prove this package in the black-box suite. Dependencies may fast-load.
fn init {
  @theory.force_prove("Coinduction")
}

///|
test "checked-in interface matches a fresh proof" {
  @coind.check_interface()
}

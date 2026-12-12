///|
/// Prove this package in the black-box suite. Dependencies may fast-load.
fn init {
  @theory.force_prove("crc32")
}

///|
test "checked-in interface matches a fresh proof" {
  @crc32.check_interface()
}

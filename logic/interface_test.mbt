///|
/// Prove this package in the black-box suite. Dependencies may fast-load.
fn init {
  @theory.force_prove("WasmLogic")
}

///|
test "checked-in interface matches a fresh proof" {
  @logic.check_interface()
}

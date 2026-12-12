// Full verification of CRC-32: `verify` proves WasmCert, the core logic and
// CRC-32 with no theory fast-loaded from its `.holi` interface, and prints a
// JSON line.

///|
fn main {
  if @env.get_env_var("WASMCERT_PROOF_TRACE") == Some("1") {
    @logic.set_trace(true)
  }
  let args = @env.args()
  if args.length() != 2 || args[1] != "verify" {
    println("usage: crc32 verify")
    @env.exit(2)
  }
  let start = @bench.monotonic_clock_start()
  let declarations = @checksum.verify() catch {
    e => {
      let row : Json = { "status": "FAIL", "error": e.to_string() }
      println(row.stringify())
      @env.exit(1)
      return
    }
  }
  let row : Json = {
    "status": "VERIFIED",
    "declarations": @json.ToJson::to_json(declarations),
    "axioms": @json.ToJson::to_json(@kernel.axioms().length()),
    "trusted": @json.ToJson::to_json(@kernel.trusted_theories().length()),
    "ms": @json.ToJson::to_json(@bench.monotonic_clock_end(start) / 1000.0),
  }
  println(row.stringify())
}

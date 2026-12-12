// Full verification of the CompCert lib/, common/, cminor/ and cfrontend/
// ports: `verify` proves them with no theory fast-loaded from its `.holi`
// interface, and prints a JSON line.

///|
fn main {
  let args = @env.args()
  if args.length() != 2 || args[1] != "verify" {
    println("usage: compcert-common verify")
    @env.exit(2)
  }
  let start = @bench.monotonic_clock_start()
  let declarations = @cfrontend.verify() catch {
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

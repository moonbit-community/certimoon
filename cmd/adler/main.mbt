// Replay WasmCert, the core logic and the complete Adler-32 source proof in a fresh
// process with interface fast loading disabled. Emit one JSON record.

///|
fn main {
  if @env.get_env_var("WASMCERT_PROOF_TRACE") == Some("1") {
    @logic.set_trace(true)
  } else {
    // Keep the ordinary CLI output machine-readable during HOL replay.
    @pp.stdout_sink.val = _ => ()
  }
  let args = @env.args()
  if args.length() != 2 || args[1] != "verify" {
    println("usage: adler verify")
    @env.exit(2)
  }
  let report = @logic.verify_release("adlerproof", @adlerproof.load, () => {
    let roots = @adlerproof.release_roots()
    assert_eq(roots.length(), 4)
    for
      required in [
        "adler_source_code", "adler_source_total", "adler_expected_source_code", "adler_expected_source_total",
      ] {
      assert_true(roots.contains(required))
    }
    roots
  }) catch {
    e => {
      let row : Json = { "status": "FAIL", "error": e.to_string() }
      println(row.stringify())
      @env.exit(1)
      return
    }
  }
  println(@json.ToJson::to_json(report).stringify())
}

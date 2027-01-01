// Replay WasmCert, the core logic and the complete flate decoder in a fresh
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
    println("usage: flate verify")
    @env.exit(2)
  }
  let report = @logic.verify_release(
    "inflateproof", @inflateproof.load, () => {
      let roots = @inflateproof.release_roots()
      assert_eq(roots.length(), 6)
      for
        name in [
          "flate_inflate_total", "flate_inflate_dict_total",
          "publish_source_code", "publish_source_total",
          "inflate_raw_source_code", "inflate_raw_source_total",
        ] {
        assert_true(roots.contains(name))
      }
      roots
    },
  ) catch {
    e => {
      let row : Json = { "status": "FAIL", "error": e.to_string() }
      println(row.stringify())
      @env.exit(1)
      return
    }
  }
  println(@json.ToJson::to_json(report).stringify())
}

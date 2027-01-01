// Replay WasmCert, the core logic and the complete zlib decoder in a fresh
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
    println("usage: zlib verify")
    @env.exit(2)
  }
  let report = @logic.verify_release(
    "zlibproof", @zlibproof.load, () => {
      let roots = @zlibproof.release_roots()
      assert_eq(roots.length(), 10)
      for
        name in [
          "adler32_update_total", "zlib_inflate_total", "zlib_inflate_total_any_layout",
          "zlib_inflate_dict_total", "zlib_header_source_code", "zlib_header_source_total",
          "zlib_check_dict_source_code", "zlib_check_dict_source_total", "zlib_trailer_source_code",
          "zlib_trailer_source_total",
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

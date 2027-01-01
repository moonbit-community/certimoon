// Replay WasmCert, the core logic and the complete gzip decoder plus all 7
// `#hol.wat` source inline-WAT kernels in a fresh process with interface fast
// loading disabled. Emit one JSON record.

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
    println("usage: gzip verify")
    @env.exit(2)
  }
  let report = @logic.verify_release(
    "gzipproof",
    @gzipproof.load,
    () => {
      let roots = @gzipproof.release_roots()
      let names = [
        "gzip_inflate_member_total",
        "gzip_inflate_total",
        "gzip_preflight_source_code",
        "gzip_preflight_source_total",
        "gzip_fixed_source_code",
        "gzip_fixed_source_total",
        "gzip_terminated_source_code",
        "gzip_terminated_source_total",
        "gzip_header_count_source_code",
        "gzip_header_count_source_total",
        "gzip_header_end_source_code",
        "gzip_header_end_source_total",
        "gzip_trailer_source_code",
        "gzip_trailer_source_total",
        "gzip_consumed_source_code",
        "gzip_consumed_source_total",
      ]
      assert_eq(roots.length(), names.length())
      for name in names {
        assert_true(roots.contains(name), msg=name)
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

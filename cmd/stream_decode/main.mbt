// Replay WasmCert, the core logic and all 14 `#hol.wat` source inline-WAT
// streaming decoder kernel proofs in a fresh process with interface fast
// loading disabled. Emit one JSON record.

///|
fn main {
  let args = @env.args()
  if args.length() != 2 || args[1] != "verify" {
    println("usage: stream_decode verify")
    @env.exit(2)
  }
  if @env.get_env_var("WASMCERT_PROOF_TRACE") == Some("1") {
    @logic.set_trace(true)
  } else {
    @pp.stdout_sink.val = _ => ()
  }
  let audit = @logic.verify_release(
    "streamdecodeproof",
    @streamdecodeproof.load,
    () => {
      let roots = @streamdecodeproof.release_roots()
      let names = [
        "sd_inflate_init_source_code", "sd_inflate_init_source_total",
        "sd_read_source_code", "sd_read_source_total",
        "sd_put_source_code", "sd_put_source_total",
        "sd_width_source_code", "sd_width_source_total",
        "sd_byte_at_source_code", "sd_byte_at_source_total",
        "sd_scan_nul_source_code", "sd_scan_nul_source_total",
        "sd_fill_source_code", "sd_fill_source_total",
        "sd_copy_source_code", "sd_copy_source_total",
        "sd_emit_source_code", "sd_emit_source_total",
        "sd_field_source_code", "sd_field_source_total",
        "sd_build_source_code", "sd_build_source_total",
        "sd_symbol_source_code", "sd_symbol_source_total",
        "sd_fast_root_source_code", "sd_fast_root_source_total",
        "sd_fast_loop_source_code", "sd_fast_loop_source_total",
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
  println(@json.ToJson::to_json(audit).stringify())
}

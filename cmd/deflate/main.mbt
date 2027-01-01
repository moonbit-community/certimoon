// Replay WasmCert, the core logic and all three encoders in a fresh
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
    println("usage: deflate verify")
    @env.exit(2)
  }
  let report = @logic.verify_release(
    "deflateproof", @deflateproof.load, () => {
      let roots = @deflateproof.release_roots()
      assert_eq(roots.length(), 51)
      for name in [
        "deflate_raw_total", "zlib_deflate_total", "gzip_deflate_total",
        "deflate_fast_total", "deflate_standard_total",
      ] {
        assert_true(roots.contains(name))
      }
      for kernel in [
        "basic_block", "begin_frame", "end_zlib", "end_gzip", "block_size",
        "standard_scan", "count_symbols", "sort_leaves", "merge_queues",
        "add_cl_leaf", "trim_lengths", "cl_order_size", "rle_encode_lengths",
        "validate_and_assign_codes", "prepare_header", "validate_runs",
        "price_dynamic", "emit_dynamic_block", "source_ptr", "output_ptr",
        "history_ptr", "history_size", "end_view",
      ] {
        assert_true(roots.contains("deflate_" + kernel + "_source_code"))
        assert_true(roots.contains("deflate_" + kernel + "_source_total"))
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

// The release audit checks the two exported calls and the schedule theorem.
// The component audit is also available for inspecting intermediate results.

///|
fn main {
  let args = @env.args()
  if args.length() != 2 || (args[1] != "verify" && args[1] != "components") {
    println("usage: stream_encode verify | components")
    @env.exit(2)
  }
  if @env.get_env_var("WASMCERT_PROOF_TRACE") == Some("1") {
    @logic.set_trace(true)
  } else {
    @pp.stdout_sink.val = _ => ()
  }
  let audit = @logic.verify_release(
    "streamencodeproof",
    @streamencodeproof.load,
    () => {
      if args[1] == "verify" {
        let roots = @streamencodeproof.release_roots()
        let names = [
          "deflate_init_total", "deflate_step_total", "stream_encode_roundtrip",
          "stream_encode_sync_roundtrip", "se_address_source_code", "se_address_source_total",
          "se_read_source_code", "se_read_source_total", "se_write_source_code",
          "se_write_source_total", "se_write_be_source_code", "se_write_be_source_total",
          "se_clear_source_code", "se_clear_source_total", "se_copy_source_code",
          "se_copy_source_total", "se_write16_source_code", "se_write16_source_total",
        ]
        assert_eq(roots.length(), names.length())
        for name in names {
          assert_true(roots.contains(name), msg=name)
        }
        return roots
      }
      let expected = @streamencodeproof.component_roots()
      assert_eq(expected.length(), 23)
      for
        root in [
          "se_shared_code", "se_init_reference", "se_step_reference", "se_pending_bound",
          "se_call_adequacy", "se_trace_roundtrip", "se_schedule_continue", "se_schedule_finish",
          "se_checksum_tail", "deflate_init_total", "se_module_specs", "se_step_short_total",
          "se_step_reject_total", "se_step_need_input_total", "se_step_drained_total",
          "se_step_done_total", "se_step_need_output_total", "se_step_flush_continue_total",
          "se_step_flush_finish_total", "se_step_fill_raw_total", "se_step_fill_zlib_total",
          "se_step_fill_gzip_total", "se_roundtrip_from_step",
        ] {
        assert_true(expected.contains(root), msg=root)
      }
      expected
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

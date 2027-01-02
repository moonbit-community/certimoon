// Replay WasmCert, the core logic and the incremental encoder `#hol.wat`
// source-WAT memory kernel proofs in a fresh process with interface fast
// loading disabled. Emit one JSON record.

///|
fn main {
  let args = @env.args()
  if args.length() != 2 || args[1] != "verify" {
    println("usage: stream_encode verify")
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
      let roots = @streamencodeproof.release_roots()
      let names = [
        "se_address_source_code", "se_address_source_total", "se_read_source_code",
        "se_read_source_total", "se_write_source_code", "se_write_source_total",
        "se_write_be_source_code", "se_write_be_source_total", "se_clear_source_code",
        "se_clear_source_total", "se_copy_source_code", "se_copy_source_total",
        "se_write16_source_code", "se_write16_source_total",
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

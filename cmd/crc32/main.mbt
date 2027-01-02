// Replay WasmCert, the core logic and all `#hol.wat` source inline-WAT CRC-32
// kernels in a fresh process with interface fast loading disabled.
// Emit one JSON record.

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
    println("usage: crc32 verify")
    @env.exit(2)
  }
  let report = @logic.verify_release("crc32proof", @crc32proof.load, () => {
    let roots = @crc32proof.release_roots()
    let names = [
      "crc32_init_table_source_code",
      "crc32_init_table_source_total",
      "crc32_update_source_code",
      "crc32_update_source_total",
    ]
    assert_eq(roots.length(), names.length())
    for name in names {
      assert_true(roots.contains(name), msg=name)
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

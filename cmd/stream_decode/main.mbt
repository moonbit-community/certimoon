// Both modes replay all registered proofs from source. Only "verify"
// requires all five unconditional release targets.

///|
fn main {
  let args = @env.args()
  if args.length() != 2 || (args[1] != "verify" && args[1] != "components") {
    println("usage: stream_decode verify | components")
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
      if args[1] == "components" {
        let goals = @streamdecodeproof.component_roots()
        assert_eq(goals.length(), 4)
        return goals
      }
      let roots = @streamdecodeproof.release_roots()
      let names = [
        "inflate_init_total", "inflate_step_total", "stream_decode_chunk_invariance",
        "zlib_stream_decode_total", "gzip_stream_decode_total",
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

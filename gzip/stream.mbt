///|
/// The state includes a sliding window, pending output and block scratch.
pub const STREAM_ENCODE_STORE_STATE_BYTES : Int32 = 98656

///|
pub const STREAM_ENCODE_FAST_STATE_BYTES : Int32 = 295264

///|
pub const STREAM_ENCODE_STANDARD_STATE_BYTES : Int32 = 459104

///|
pub fn stream_encode_state_bytes(mode : EncodeMode) -> Int32 {
  match mode {
    Store => STREAM_ENCODE_STORE_STATE_BYTES
    Fast => STREAM_ENCODE_FAST_STATE_BYTES
    Standard => STREAM_ENCODE_STANDARD_STATE_BYTES
  }
}

///|
pub using @flate {
  type StreamStatus,
  type FlushAction,
  type StreamError,
  type StreamProgress,
}

///|
/// An encoder for a single gzip stream. The state persists across calls.
#cfg(target="wasm")
struct IncrementalEncoder {
  state : FixedArray[Byte]
  table : FixedArray[Byte]
}

///|
/// Start a stream. The optional table can be reused across members.
#cfg(target="wasm")
pub fn IncrementalEncoder::new(
  mode~ : EncodeMode = Store,
  table? : @crc32.Table,
) -> IncrementalEncoder {
  let code = match mode {
    Store => 0
    Fast => 1
    Standard => 2
  }
  let state = @flate.stream_encode_init_state(
    2,
    code,
    stream_encode_state_bytes(mode),
  )
  {
    state,
    table: (match table {
      Some(t) => t
      None => @crc32.Table::new()
    }).borrow_bytes(),
  }
}

///|
/// Advance using caller-provided slices. On NeedOutput, retry with the
/// unconsumed suffix and the same action. Finish with no more input is
/// idempotent after Done. An invalid call leaves the encoder unchanged.
#cfg(target="wasm")
pub fn IncrementalEncoder::step(
  self : IncrementalEncoder,
  src : Bytes,
  dst : FixedArray[Byte],
  src_off~ : Int32 = 0,
  src_len? : Int32,
  dst_off~ : Int32 = 0,
  dst_cap? : Int32,
  action~ : FlushAction = Continue,
) -> Result[StreamProgress, StreamError] {
  @flate.stream_step_with(
    self.state,
    self.table,
    src,
    dst,
    src_off~,
    src_len?,
    dst_off~,
    dst_cap?,
    action~,
  )
}

///|
/// Accept the entire chunk and return only newly available output. The
/// final block can remain buffered until more input arrives or finish runs.
#cfg(target="wasm")
pub fn IncrementalEncoder::push(
  self : IncrementalEncoder,
  src : Bytes,
) -> Result[Bytes, StreamError] {
  @flate.stream_collect_with(self.state, src, self.table, Continue)
}

///|
/// Accept an optional chunk, flush all buffered data to a byte-aligned
/// sync boundary (`00 00 ff ff`), and keep the stream open for more input.
#cfg(target="wasm")
pub fn IncrementalEncoder::sync_flush(
  self : IncrementalEncoder,
  src~ : Bytes = b"",
) -> Result[Bytes, StreamError] {
  @flate.stream_collect_with(self.state, src, self.table, SyncFlush)
}

///|
/// Supply an optional last chunk, close the stream and drain all output.
#cfg(target="wasm")
pub fn IncrementalEncoder::finish(
  self : IncrementalEncoder,
  src~ : Bytes = b"",
) -> Result[Bytes, StreamError] {
  @flate.stream_collect_with(self.state, src, self.table, Finish)
}

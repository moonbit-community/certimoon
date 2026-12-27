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
#derive(Eq, Debug)
pub(all) enum FlushAction {
  Continue
  Finish
  SyncFlush
}

///|
#derive(Eq, Debug)
pub(all) enum StreamStatus {
  Done
  NeedInput
  NeedOutput
  Flushed
}

///|
#derive(Eq, Debug)
pub(all) enum StreamError {
  Invalid
  StateTooSmall
  WorkspaceTooSmall
}

///|
/// Byte counts are for this call only, relative to the supplied slices.
#derive(Eq, Debug)
pub(all) struct StreamProgress {
  status : StreamStatus
  consumed : Int32
  produced : Int32
}

///|
/// An encoder for a single raw DEFLATE stream. The state persists across calls.
#cfg(target="wasm")
struct IncrementalEncoder {
  state : FixedArray[Byte]
  table : FixedArray[Byte]
}

///|
/// Map a negative streaming encoder status code to a StreamError.
#cfg(target="wasm")
pub fn stream_error_of_code(code : Int32) -> StreamError {
  match code {
    -8 => StateTooSmall
    -4 => WorkspaceTooSmall
    _ => Invalid
  }
}

///|
/// Allocate and initialize the shared streaming encoder state buffer.
#cfg(target="wasm")
pub fn stream_encode_init_state(
  format : Int32,
  mode_code : Int32,
  state_bytes : Int32,
  dict? : Bytes,
) -> FixedArray[Byte] {
  let state = FixedArray::make(state_bytes, b'\x00')
  let rc = @stream.deflate_init(
    state,
    format,
    mode_code,
    dict.unwrap_or(b""),
    (dict is Some(_)).to_int(),
  )
  // Both the configuration and the exact capacity are chosen here.
  guard rc == 0 else { abort("invalid stream encoder configuration") }
  state
}

///|
/// Shared low-level step driver for raw DEFLATE, zlib, and gzip encoders.
#cfg(target="wasm")
pub fn stream_step_with(
  state : FixedArray[Byte],
  table : FixedArray[Byte],
  src : Bytes,
  dst : FixedArray[Byte],
  src_off~ : Int32 = 0,
  src_len? : Int32,
  dst_off~ : Int32 = 0,
  dst_cap? : Int32,
  action~ : FlushAction = Continue,
) -> Result[StreamProgress, StreamError] {
  let code = @stream.deflate_step(
    state,
    src,
    src_off,
    src_len.unwrap_or(src.length() - src_off),
    dst,
    dst_off,
    dst_cap.unwrap_or(dst.length() - dst_off),
    table,
    match action {
      Continue => 0
      Finish => 1
      SyncFlush => 2
    },
  )
  if code < 0 {
    return Err(stream_error_of_code(code))
  }
  let status : StreamStatus = match code {
    0 => Done
    1 => NeedInput
    4 => Flushed
    _ => NeedOutput
  }
  Ok({
    status,
    consumed: @stream.read(state, 0),
    produced: @stream.read(state, 4),
  })
}

///|
/// Shared allocating collection driver for push, sync_flush, and finish.
#cfg(target="wasm")
pub fn stream_collect_with(
  state : FixedArray[Byte],
  src : Bytes,
  table : FixedArray[Byte],
  action : FlushAction,
) -> Result[Bytes, StreamError] {
  let code = match action {
    Continue => 0
    Finish => 1
    SyncFlush => 2
  }
  @stream.collect(state, src, table, code).map_err(stream_error_of_code)
}

///|
/// Start a stream. An explicitly supplied empty dictionary is distinct from absence.
#cfg(target="wasm")
pub fn IncrementalEncoder::new(
  mode~ : EncodeMode = Store,
  dict? : Bytes,
) -> IncrementalEncoder {
  let code = match mode {
    Store => 0
    Fast => 1
    Standard => 2
  }
  let state = stream_encode_init_state(
    0,
    code,
    stream_encode_state_bytes(mode),
    dict?,
  )
  { state, table: FixedArray::make(0, b'\x00'), }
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
  stream_step_with(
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
  stream_collect_with(self.state, src, self.table, Continue)
}

///|
/// Accept an optional chunk, flush all buffered data to a byte-aligned
/// sync boundary (`00 00 ff ff`), and keep the stream open for more input.
#cfg(target="wasm")
pub fn IncrementalEncoder::sync_flush(
  self : IncrementalEncoder,
  src~ : Bytes = b"",
) -> Result[Bytes, StreamError] {
  stream_collect_with(self.state, src, self.table, SyncFlush)
}

///|
/// Supply an optional last chunk, close the stream and drain all output.
#cfg(target="wasm")
pub fn IncrementalEncoder::finish(
  self : IncrementalEncoder,
  src~ : Bytes = b"",
) -> Result[Bytes, StreamError] {
  stream_collect_with(self.state, src, self.table, Finish)
}

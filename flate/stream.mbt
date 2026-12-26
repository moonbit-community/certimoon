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
/// Start a stream. An explicitly supplied empty dictionary is distinct from absence.
#cfg(target="wasm")
pub fn IncrementalEncoder::new(
  mode~ : EncodeMode = Store,
  dict? : Bytes,
) -> IncrementalEncoder {
  let state = FixedArray::make(stream_encode_state_bytes(mode), b'\x00')
  let code = match mode {
    Store => 0
    Fast => 1
    Standard => 2
  }
  let rc = @stream.deflate_init(
    state,
    0,
    code,
    dict.unwrap_or(b""),
    (dict is Some(_)).to_int(),
  )
  // Both the configuration and the exact capacity are chosen here.
  guard rc == 0 else { abort("invalid stream encoder configuration") }
  { state, table: FixedArray::make(0, b'\x00'), }
}

///|
#cfg(target="wasm")
fn stream_error(code : Int32) -> StreamError {
  match code {
    -8 => StateTooSmall
    -4 => WorkspaceTooSmall
    _ => Invalid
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
  let code = @stream.deflate_step(
    self.state,
    src,
    src_off,
    src_len.unwrap_or(src.length() - src_off),
    dst,
    dst_off,
    dst_cap.unwrap_or(dst.length() - dst_off),
    self.table,
    match action {
      Continue => 0
      Finish => 1
      SyncFlush => 2
    },
  )
  if code < 0 {
    return Err(stream_error(code))
  }
  let status : StreamStatus = match code {
    0 => Done
    1 => NeedInput
    4 => Flushed
    _ => NeedOutput
  }
  Ok({
    status,
    consumed: @stream.read(self.state, 0),
    produced: @stream.read(self.state, 4),
  })
}

///|
/// Accept the entire chunk and return only newly available output. The
/// final block can remain buffered until more input arrives or finish runs.
#cfg(target="wasm")
pub fn IncrementalEncoder::push(
  self : IncrementalEncoder,
  src : Bytes,
) -> Result[Bytes, StreamError] {
  @stream.collect(self.state, src, self.table, 0).map_err(stream_error)
}

///|
/// Accept an optional chunk, flush all buffered data to a byte-aligned
/// sync boundary (`00 00 ff ff`), and keep the stream open for more input.
#cfg(target="wasm")
pub fn IncrementalEncoder::sync_flush(
  self : IncrementalEncoder,
  src~ : Bytes = b"",
) -> Result[Bytes, StreamError] {
  @stream.collect(self.state, src, self.table, 2).map_err(stream_error)
}

///|
/// Supply an optional last chunk, close the stream and drain all output.
#cfg(target="wasm")
pub fn IncrementalEncoder::finish(
  self : IncrementalEncoder,
  src~ : Bytes = b"",
) -> Result[Bytes, StreamError] {
  @stream.collect(self.state, src, self.table, 1).map_err(stream_error)
}

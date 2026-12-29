///|
/// Includes the history ring and all scratch space for a single raw stream.
pub const STREAM_DECODE_STATE_BYTES : Int32 = 40960

///|
#derive(Eq, Debug)
pub(all) enum StreamDecodeError {
  Invalid
  StateTooSmall
}

///|
/// A decoder for one RFC 1951 member. Use step to retain trailing data.
#cfg(target="wasm")
struct IncrementalDecoder {
  state : FixedArray[Byte]
  mut dict : Bytes?
  table : FixedArray[Byte]
}

///|
/// Only the final 32768 bytes of dict contribute to match history.
#cfg(target="wasm")
pub fn IncrementalDecoder::new(dict? : Bytes) -> IncrementalDecoder {
  let state = FixedArray::make(STREAM_DECODE_STATE_BYTES, b'\x00')
  guard @decoder.inflate_init(state, 0) == 0 else {
    abort("invalid raw decoder configuration")
  }
  { state, dict, table: FixedArray::make(0, b'\x00'), }
}

///|
/// Map a raw streaming decoder error code to StreamDecodeError.
#cfg(target="wasm")
pub fn decode_error_of_code(code : Int32) -> StreamDecodeError {
  match code {
    -8 => StateTooSmall
    _ => Invalid
  }
}

///|
/// Shared low-level step driver for raw DEFLATE, zlib, and gzip decoders.
#cfg(target="wasm")
pub fn[E] stream_decode_step_with(
  state : FixedArray[Byte],
  src : Bytes,
  src_off : Int32,
  src_len : Int32,
  dst : FixedArray[Byte],
  dst_off : Int32,
  dst_cap : Int32,
  dict : Bytes?,
  table : FixedArray[Byte],
  eof : Bool,
  map_error : (Int32) -> E,
) -> Result[StreamProgress, E] {
  let rc = @decoder.inflate_step(
    state,
    src,
    src_off,
    src_len,
    dst,
    dst_off,
    dst_cap,
    dict.unwrap_or(b""),
    (dict is Some(_)).to_int(),
    table,
    eof.to_int(),
  )
  let status : StreamStatus = match rc {
    0 => Done
    1 => NeedInput
    2 => NeedOutput
    _ => return Err(map_error(rc))
  }
  Ok({
    status,
    consumed: @decoder.read(state, 0),
    produced: @decoder.read(state, 4),
  })
}

///|
/// Shared allocating collection driver for streaming decoders.
/// When `on_done(consumed_offset)` returns true after a `Done` status, the loop
/// continues draining the remainder of `chunk` (used for concatenated gzip).
#cfg(target="wasm")
pub fn[E] stream_decode_collect_with(
  chunk : Bytes,
  step_fn : (Int32, Int32, FixedArray[Byte]) -> Result[StreamProgress, E],
  on_done~ : (Int32) -> Bool = _ => false,
) -> Result[Bytes, E] {
  let output = @buffer.Buffer()
  let dst = FixedArray::make(
    if chunk.length() < 32 {
      512
    } else {
      32768
    },
    b'\x00',
  )
  let mut i = 0
  for ;; {
    match step_fn(i, chunk.length() - i, dst) {
      Err(e) => return Err(e)
      Ok(r) => {
        i += r.consumed
        if r.produced > 0 {
          output.write_bytesview(decode_payload(dst)[:r.produced])
        }
        if r.status == Done && on_done(i) {
          continue
        }
        if r.status != NeedOutput {
          return Ok(output.to_bytes())
        }
      }
    }
  }
}

///|
/// Supply a slice and mark the last slice with eof=true. On NeedOutput,
/// advance by consumed and resubmit the suffix, including an empty suffix.
/// NeedInput consumes the whole slice. Done stops at the first member.
/// Invalid slices leave the decoder resumable. Bad data is terminal.
#cfg(target="wasm")
pub fn IncrementalDecoder::step(
  self : IncrementalDecoder,
  src : Bytes,
  src_off : Int32,
  src_len : Int32,
  dst : FixedArray[Byte],
  dst_off : Int32,
  dst_cap : Int32,
  eof~ : Bool = false,
) -> Result[StreamProgress, StreamDecodeError] {
  let res = stream_decode_step_with(
    self.state,
    src,
    src_off,
    src_len,
    dst,
    dst_off,
    dst_cap,
    self.dict,
    self.table,
    eof,
    decode_error_of_code,
  )
  if @decoder.read(self.state, 12) != 1 {
    self.dict = None
  }
  res
}

///|
/// Collect the newly decoded bytes, ignoring any suffix after the first
/// member. A call can return empty bytes while a header is incomplete.
#cfg(target="wasm")
pub fn IncrementalDecoder::push(
  self : IncrementalDecoder,
  chunk : Bytes,
  eof~ : Bool = false,
) -> Result[Bytes, StreamDecodeError] {
  stream_decode_collect_with(chunk, (off, len, dst) => {
    self.step(chunk, off, len, dst, 0, dst.length(), eof~)
  })
}

///|
/// Signal end of input. An unfinished stream gives Invalid.
#cfg(target="wasm")
pub fn IncrementalDecoder::finish(
  self : IncrementalDecoder,
) -> Result[Bytes, StreamDecodeError] {
  self.push(b"", eof=true)
}

///|
/// The buffer copies this borrowed view before the next step reuses dst.
#cfg(target="wasm")
fn decode_payload(dst : FixedArray[Byte]) -> Bytes = "%identity"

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
  let rc = @decoder.inflate_step(
    self.state,
    src,
    src_off,
    src_len,
    dst,
    dst_off,
    dst_cap,
    self.dict.unwrap_or(b""),
    (self.dict is Some(_)).to_int(),
    self.table,
    eof.to_int(),
  )
  if @decoder.read(self.state, 12) != 1 {
    self.dict = None
  }
  let status : StreamStatus = match rc {
    0 => Done
    1 => NeedInput
    2 => NeedOutput
    -8 => return Err(StateTooSmall)
    _ => return Err(Invalid)
  }
  Ok({
    status,
    consumed: @decoder.read(self.state, 0),
    produced: @decoder.read(self.state, 4),
  })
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
    match self.step(chunk, i, chunk.length() - i, dst, 0, dst.length(), eof~) {
      Err(e) => return Err(e)
      Ok(r) => {
        i += r.consumed
        if r.produced > 0 {
          output.write_bytesview(decode_payload(dst)[:r.produced])
        }
        if r.status != NeedOutput {
          return Ok(output.to_bytes())
        }
      }
    }
  }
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

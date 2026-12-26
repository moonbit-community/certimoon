///|
/// Includes the history ring and all scratch space for a single zlib stream.
pub const STREAM_DECODE_STATE_BYTES : Int32 = 40960

///|
#derive(Eq, Debug)
pub(all) enum StreamDecodeError {
  Invalid
  StateTooSmall
  ChecksumMismatch
  NeedDictionary(UInt)
  WrongDictionary(UInt)
}

///|
/// A decoder for one RFC 1950 zlib member (with optional FDICT preset dictionary).
/// On NeedDictionary or WrongDictionary, call set_dict and resume with the
/// unconsumed suffix (advance by last_consumed()).
#cfg(target="wasm")
struct IncrementalDecoder {
  state : FixedArray[Byte]
  mut dict : Bytes?
  table : FixedArray[Byte]
}

///|
/// Start a zlib streaming decoder. If the stream sets FDICT and no matching
/// dictionary was pre-supplied, step/push returns NeedDictionary(dictid)
/// and remains resumable after set_dict.
#cfg(target="wasm")
pub fn IncrementalDecoder::new(dict? : Bytes) -> IncrementalDecoder {
  let state = FixedArray::make(STREAM_DECODE_STATE_BYTES, b'\x00')
  guard @decoder.inflate_init(state, 1) == 0 else {
    abort("invalid zlib decoder configuration")
  }
  { state, dict, table: FixedArray::make(0, b'\x00') }
}

///|
/// Supply or replace the preset dictionary before resuming after
/// NeedDictionary or WrongDictionary.
#cfg(target="wasm")
pub fn IncrementalDecoder::set_dict(
  self : IncrementalDecoder,
  dict : Bytes,
) -> Unit {
  self.dict = Some(dict)
}

///|
/// Requested DICTID written when a zlib stream has FDICT=1.
#cfg(target="wasm")
pub fn IncrementalDecoder::dict_id(self : IncrementalDecoder) -> UInt {
  @decoder.read(self.state, 8).reinterpret_as_uint()
}

///|
/// Bytes consumed by the most recent step call (useful when resuming after
/// NeedDictionary or WrongDictionary).
#cfg(target="wasm")
pub fn IncrementalDecoder::last_consumed(self : IncrementalDecoder) -> Int32 {
  @decoder.read(self.state, 0)
}

///|
/// Supply a slice and mark the last slice with eof=true. On NeedOutput,
/// advance by consumed and resubmit the suffix. On NeedDictionary or
/// WrongDictionary, advance by last_consumed(), call set_dict, and retry.
/// Done stops at the exact end of the 4-byte Adler-32 trailer.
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
  let phase = @decoder.read(self.state, 12)
  if phase != 12 && phase != 13 && phase != 14 {
    self.dict = None
  }
  let status : StreamStatus = match rc {
    0 => Done
    1 => NeedInput
    2 => NeedOutput
    3 => return Err(NeedDictionary(self.dict_id()))
    -6 => return Err(WrongDictionary(self.dict_id()))
    -7 => return Err(ChecksumMismatch)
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
/// Collect newly decoded bytes from a chunk, ignoring any suffix after the
/// member trailer. Returns NeedDictionary/WrongDictionary if FDICT=1 and the
/// supplied dictionary is missing or mismatched.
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

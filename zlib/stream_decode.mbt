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
#cfg(target="wasm")
fn IncrementalDecoder::decode_error(
  self : IncrementalDecoder,
  code : Int32,
) -> StreamDecodeError {
  match code {
    3 => NeedDictionary(self.dict_id())
    -6 => WrongDictionary(self.dict_id())
    -7 => ChecksumMismatch
    -8 => StateTooSmall
    _ => Invalid
  }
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
  let res = @flate.stream_decode_step_with(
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
    rc => self.decode_error(rc),
  )
  let phase = @decoder.read(self.state, 12)
  if phase != 12 && phase != 13 && phase != 14 {
    self.dict = None
  }
  res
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
  @flate.stream_decode_collect_with(chunk, (off, len, dst) => {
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

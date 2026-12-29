///|
/// Decode the first zlib member, allowing trailing input.
/// A negative output limit is rejected before allocating a buffer.
#cfg(target="wasm")
pub fn decode_prefix(
  input : Bytes,
  max_output : Int,
) -> Result[DecodePrefixResult, DecodeError] {
  decode_member(input, None, max_output, true)
}

///|
#cfg(target="wasm")
fn requested_id(work : FixedArray[Byte]) -> UInt {
  (work[8].to_int() | (work[9].to_int() << 8) |
    (work[10].to_int() << 16) | (work[11].to_int() << 24)).reinterpret_as_uint()
}

///|
#cfg(target="wasm")
fn decode_member(
  input : Bytes,
  dict : Bytes?,
  max_output : Int,
  legacy : Bool,
) -> Result[DecodePrefixResult, DecodeError] {
  if max_output < 0 {
    return Err(OutputFull)
  }
  let dst = FixedArray::make(max_output, b'\x00')
  let work = FixedArray::make(WORKSPACE_BYTES, b'\x00')
  let n = if legacy {
    @kernel.zlib_inflate(input, dst, work)
  } else {
    match dict {
      None => inflate_into_dict(input, dst, b"", 0, work)
      Some(bytes) => inflate_into_dict(input, dst, bytes, 1, work)
    }
  }
  match n {
    STATUS_OUTPUT_FULL => Err(OutputFull)
    STATUS_UNSUPPORTED_DICTIONARY => Err(UnsupportedDictionary)
    STATUS_WORKSPACE_TOO_SMALL => Err(WorkspaceTooSmall)
    STATUS_NEED_DICTIONARY => Err(NeedDictionary(requested_id(work)))
    STATUS_WRONG_DICTIONARY => Err(WrongDictionary(requested_id(work)))
    STATUS_CHECKSUM_MISMATCH => Err(ChecksumMismatch)
    _ if n < 0 => Err(Invalid)
    _ => {
      let consumed = work[0].to_int() |
        (work[1].to_int() << 8) |
        (work[2].to_int() << 16) |
        (work[3].to_int() << 24)
      Ok({ output: Bytes::from_array(dst[:n]), consumed, })
    }
  }
}

///|
/// Decode one zlib member and ignore any trailing bytes.
/// Use `decode_prefix` to recover the first unconsumed offset.
#cfg(target="wasm")
pub fn decode(input : Bytes, max_output : Int) -> Result[Bytes, DecodeError] {
  decode_prefix(input, max_output).map(r => r.output)
}

///|
/// Decode one member with a preset dictionary. Pass None to discover the
/// requested DICTID. Some(b"") explicitly supplies the empty dictionary.
/// If FDICT is clear, any supplied dictionary is ignored.
#cfg(target="wasm")
pub fn decode_prefix_with_dict(
  input : Bytes,
  dict : Bytes?,
  max_output : Int,
) -> Result[DecodePrefixResult, DecodeError] {
  decode_member(input, dict, max_output, false)
}

///|
/// Decode the first stream with the same dictionary policy as
/// decode_prefix_with_dict and discard the consumed input length.
#cfg(target="wasm")
pub fn decode_with_dict(
  input : Bytes,
  dict : Bytes?,
  max_output : Int,
) -> Result[Bytes, DecodeError] {
  decode_prefix_with_dict(input, dict, max_output).map(r => r.output)
}

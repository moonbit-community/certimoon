///|
/// Decode the first stored-block zlib member, allowing trailing input.
/// A negative output limit is rejected before allocating a buffer.
#cfg(target="wasm")
pub fn decode_prefix(
  input : Bytes,
  max_output : Int,
) -> Result[DecodePrefixResult, DecodeError] {
  if max_output < 0 {
    return Err(OutputFull)
  }
  // A stored stream cannot produce more bytes than its input contains.
  let dst = FixedArray::make(max_output.min(input.length()), b'\x00')
  let work = FixedArray::make(WORKSPACE_BYTES, b'\x00')
  let n = @kernel.zlib_inflate(input, dst, work)
  match n {
    STATUS_OUTPUT_FULL => Err(OutputFull)
    STATUS_UNSUPPORTED_DICTIONARY => Err(UnsupportedDictionary)
    STATUS_WORKSPACE_TOO_SMALL => Err(WorkspaceTooSmall)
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
/// Decode one stored-block zlib member and ignore any trailing bytes.
/// Use `decode_prefix` to recover the first unconsumed offset.
#cfg(target="wasm")
pub fn decode(input : Bytes, max_output : Int) -> Result[Bytes, DecodeError] {
  decode_prefix(input, max_output).map(r => r.output)
}

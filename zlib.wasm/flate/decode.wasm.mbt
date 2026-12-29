///|
/// Decode the first raw DEFLATE stream, allowing trailing input.
/// A negative output limit is rejected before allocating a buffer.
#cfg(target="wasm")
pub fn decode_prefix(
  input : Bytes,
  max_output : Int,
) -> Result[DecodePrefixResult, DecodeError] {
  decode_prefix_with_dict(input, b"", max_output)
}

///|
/// Decode a raw stream using up to 32 KiB of trailing dictionary bytes.
/// The output limit and returned bytes exclude dictionary history.
#cfg(target="wasm")
pub fn decode_prefix_with_dict(
  input : Bytes,
  dict : Bytes,
  max_output : Int,
) -> Result[DecodePrefixResult, DecodeError] {
  if max_output < 0 {
    return Err(OutputFull)
  }
  let dst = FixedArray::make(max_output, b'\x00')
  let work = FixedArray::make(WORKSPACE_BYTES, b'\x00')
  let n = inflate_into_dict(input, dst, dict, work)
  match n {
    STATUS_OUTPUT_FULL => Err(OutputFull)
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
/// Decode one raw DEFLATE stream and ignore any trailing bytes.
/// Use `decode_prefix` to recover the first unconsumed offset.
#cfg(target="wasm")
pub fn decode(input : Bytes, max_output : Int) -> Result[Bytes, DecodeError] {
  decode_prefix(input, max_output).map(r => r.output)
}

///|
/// Decode into disjoint caller buffers. On success return the number of
/// bytes written and publish the consumed input length in work[0..4] (LE).
/// A short workspace returns -4 without writing. Invalid data (-1) and
/// output overflow (-2) leave the previously committed commands in dst.
#cfg(target="wasm")
pub using @inflate {inflate_into, inflate_into_dict}

///|
/// Decode the first stream with the same dictionary policy as
/// decode_prefix_with_dict and discard the consumed input length.
#cfg(target="wasm")
pub fn decode_with_dict(
  input : Bytes,
  dict : Bytes,
  max_output : Int,
) -> Result[Bytes, DecodeError] {
  decode_prefix_with_dict(input, dict, max_output).map(r => r.output)
}

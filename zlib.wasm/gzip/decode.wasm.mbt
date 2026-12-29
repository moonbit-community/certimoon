///|
/// Borrowed entry points for callers with an initialized raw table.
pub using @kernel { gzip_inflate_member, gzip_inflate }

///|
/// Decode the first member without copying input or allocating buffers.
/// Use disjoint buffers. The first workspace word gives bytes consumed.
#borrow(src, dst, table, work)
pub fn inflate_member_into(
  src : Bytes,
  dst : FixedArray[Byte],
  table : @crc32.Table,
  work : FixedArray[Byte],
) -> Int {
  @kernel.gzip_inflate_member(src, dst, table.borrow_bytes(), work)
}

///|
/// Decode a nonempty sequence of complete members into disjoint buffers.
/// A negative status can leave previously decoded bytes in dst.
#borrow(src, dst, table, work)
pub fn inflate_into(
  src : Bytes,
  dst : FixedArray[Byte],
  table : @crc32.Table,
  work : FixedArray[Byte],
) -> Int {
  @kernel.gzip_inflate(src, dst, table.borrow_bytes(), work)
}

///|
fn decode_bounded(
  input : Bytes,
  max_output : Int,
  prefix : Bool,
) -> Result[DecodePrefixResult, DecodeError] {
  if max_output < 0 { return Err(OutputFull) }
  let dst = FixedArray::make(max_output, b'\x00')
  let work = FixedArray::make(WORKSPACE_BYTES, b'\x00')
  let table = @crc32.Table::new()
  let n = if prefix {
    inflate_member_into(input, dst, table, work)
  } else {
    inflate_into(input, dst, table, work)
  }
  match n {
    STATUS_OUTPUT_FULL => Err(OutputFull)
    STATUS_WORKSPACE_TOO_SMALL => Err(WorkspaceTooSmall)
    STATUS_CHECKSUM_MISMATCH => Err(ChecksumMismatch)
    _ if n < 0 => Err(Invalid)
    _ => {
      let consumed = work[0].to_int() | (work[1].to_int() << 8) |
        (work[2].to_int() << 16) | (work[3].to_int() << 24)
      Ok({ output: Bytes::from_array(dst[:n]), consumed, })
    }
  }
}

///|
/// Decode the first gzip member and report its complete byte length.
pub fn decode_prefix(
  input : Bytes,
  max_output : Int,
) -> Result[DecodePrefixResult, DecodeError] {
  decode_bounded(input, max_output, true)
}

///|
/// Decode all gzip members, rejecting empty input and trailing garbage.
/// The output limit applies to the entire sequence.
pub fn decode(input : Bytes, max_output : Int) -> Result[Bytes, DecodeError] {
  decode_bounded(input, max_output, false).map(r => r.output)
}

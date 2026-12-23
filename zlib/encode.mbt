///|
/// Bytes of caller-owned scratch required by Store.
pub const ENCODE_WORKSPACE_BYTES : Int = 64

///|
#derive(Eq, Debug)
pub(all) enum EncodeMode {
  Store
  Fast
  Standard
}

///|
/// Control words, one token per input byte and 16K hash heads.
pub const ENCODE_FAST_WORKSPACE_BYTES : Int = 196672

///|
/// Fast workspace, reserved links and 32 KiB for dynamic Huffman tables.
pub const ENCODE_STANDARD_WORKSPACE_BYTES : Int = 360512

///|
pub fn encode_workspace_bytes(mode : EncodeMode) -> Int {
  match mode {
    Store => ENCODE_WORKSPACE_BYTES
    Fast => ENCODE_FAST_WORKSPACE_BYTES
    Standard => ENCODE_STANDARD_WORKSPACE_BYTES
  }
}

///|
#derive(Eq, Debug)
pub(all) enum EncodeError {
  Invalid
  OutputFull
  WorkspaceTooSmall
}

///|
/// Exact Store size and upper bound for Fast and Standard. Returns -1 for a negative length or a size above Int::MAX.
#cfg(target="wasm")
pub fn deflate_bound(n : Int, dict? : Bytes) -> Int {
  @deflate.bound(n, if dict is Some(_) { 10 } else { 6 })
}

///|
/// Write to disjoint caller buffers. On -2 the first two little-endian
/// workspace words give committed input and output. Short scratch returns -4.
#cfg(target="wasm")
#borrow(src, dst, work)
pub fn deflate_into(
  src : Bytes, dst : FixedArray[Byte], work : FixedArray[Byte],
  mode? : EncodeMode = Store, dict? : Bytes,
) -> Int {
  let code = match mode { Store => 0; Fast => 1; Standard => 2 }
  match dict {
    None => @deflate.zlib_deflate(src, dst, code, b"", 0, work)
    Some(bytes) => @deflate.zlib_deflate(src, dst, code, bytes, 1, work)
  }
}

///|
/// Encode a single zlib stream with stored, fixed or dynamic blocks.
#cfg(target="wasm")
pub fn encode(
  src : Bytes, mode? : EncodeMode = Store, dict? : Bytes,
) -> Result[Bytes, EncodeError] {
  let capacity = deflate_bound(src.length(), dict?)
  if capacity < 0 { return Err(OutputFull) }
  let dst = FixedArray::make(capacity, b'\x00')
  let work = FixedArray::make(encode_workspace_bytes(mode), b'\x00')
  match deflate_into(src, dst, work, mode~, dict?) {
    STATUS_OUTPUT_FULL => Err(OutputFull)
    STATUS_WORKSPACE_TOO_SMALL => Err(WorkspaceTooSmall)
    n if n < 0 => Err(Invalid)
    n => Ok(Bytes::from_array(dst[:n]))
  }
}

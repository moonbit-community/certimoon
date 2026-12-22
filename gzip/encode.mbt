///|
/// Bytes of caller-owned scratch required by Store.
pub const ENCODE_WORKSPACE_BYTES : Int = 64

///|
#derive(Eq, Debug)
pub(all) enum EncodeMode {
  Store
}

///|
#derive(Eq, Debug)
pub(all) enum EncodeError {
  Invalid
  OutputFull
  WorkspaceTooSmall
}

///|
/// Exact stored size. Returns -1 for a negative length or a size above Int::MAX.
#cfg(target="wasm")
pub fn deflate_bound(n : Int) -> Int {
  @deflate.bound(n, 18)
}

///|
/// Write to disjoint caller buffers. On -2 the first two little-endian
/// workspace words give committed input and output. Short scratch returns -4.
#cfg(target="wasm")
#borrow(src, dst, table, work)
pub fn deflate_into(
  src : Bytes, dst : FixedArray[Byte], table : @crc32.Table, work : FixedArray[Byte],
  mode? : EncodeMode = Store,
) -> Int {
  let code = match mode { Store => 0 }
  @deflate.gzip_deflate(src, dst, code, table.borrow_bytes(), work)
}

///|
/// Encode a single gzip stream in byte-aligned stored blocks.
#cfg(target="wasm")
pub fn encode(
  src : Bytes, mode? : EncodeMode = Store,
) -> Result[Bytes, EncodeError] {
  let capacity = deflate_bound(src.length())
  if capacity < 0 { return Err(OutputFull) }
  let dst = FixedArray::make(capacity, b'\x00')
  let work = FixedArray::make(ENCODE_WORKSPACE_BYTES, b'\x00')
  match deflate_into(src, dst, @crc32.Table::new(), work, mode~) {
    STATUS_OUTPUT_FULL => Err(OutputFull)
    STATUS_WORKSPACE_TOO_SMALL => Err(WorkspaceTooSmall)
    n if n < 0 => Err(Invalid)
    n => Ok(Bytes::from_array(dst[:n]))
  }
}

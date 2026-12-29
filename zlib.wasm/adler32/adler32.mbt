///|
/// Continue an Adler-32 checksum over `src[off:off+len]` without allocating.
/// Pass `1U` as the initial seed for a new stream. Aborts on invalid bounds.
#borrow(src)
pub fn update_bytes(
  adler : UInt,
  src : Bytes,
  off : Int,
  len : Int,
) -> UInt {
  guard off >= 0 && len >= 0 && off <= src.length() - len else {
    abort("adler32: invalid slice")
  }
  @kernel.adler32_update(adler.reinterpret_as_int(), src, off, len).reinterpret_as_uint()
}

///|
/// Continue an Adler-32 checksum over a `BytesView` without copying.
pub fn update(adler : UInt, data : BytesView) -> UInt {
  update_bytes(adler, data.data(), data.start_offset(), data.length())
}

///|
/// Compute a one-shot Adler-32 checksum (RFC 1950).
pub fn checksum(data : BytesView) -> UInt {
  update(1U, data)
}

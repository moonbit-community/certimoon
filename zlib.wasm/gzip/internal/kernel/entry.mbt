///|
/// Decode at absolute source and destination offsets. The successful
/// preflight returns zero, the initial CRC and empty dictionary size.
#borrow(src, dst, crc_table, work)
fn decode_range(
  src : Bytes,
  dst : FixedArray[Byte],
  crc_table : FixedArray[Byte],
  work : FixedArray[Byte],
  start : Int,
  offset : Int,
) -> Int {
  let len = src.length()
  let cap = dst.length() - offset
  let size = work.length()
  let zero = preflight(size, crc_table.length())
  if zero < 0 { return zero }
  let extra = fixed(src, len, start)
  if extra < 0 { return extra }
  let name = terminated(src, len, start, extra, 8)
  if name < 0 { return name }
  let comment = terminated(src, len, start, name, 16)
  if comment < 0 { return comment }
  let count = header_count(src, start, comment)
  let hc = @crc32.crc32_update(zero, src, start, count, crc_table)
  let body = header_end(src, len, comment, count, hc)
  if body < 0 { return body }
  let n = @inflate.inflate_raw(
    src, body, len, dst, offset, cap, src, zero, 32768, work, size,
  )
  if n < 0 { return n }
  let crc = @crc32.crc32_update(zero, payload(dst), offset, n, crc_table)
  trailer(src, len, work, body, n, crc)
}

///|
/// Decode exactly one member, leaving any following bytes for the caller.
#borrow(src, dst, crc_table, work)
pub fn gzip_inflate_member(
  src : Bytes,
  dst : FixedArray[Byte],
  crc_table : FixedArray[Byte],
  work : FixedArray[Byte],
) -> Int {
  decode_range(src, dst, crc_table, work, 0, 0)
}

///|
/// Each successful iteration advances by at least a header and trailer.
/// A zero-length input fails the first fixed-header check.
#borrow(src, dst, crc_table, work)
pub fn gzip_inflate(
  src : Bytes,
  dst : FixedArray[Byte],
  crc_table : FixedArray[Byte],
  work : FixedArray[Byte],
) -> Int {
  let len = src.length()
  let mut pos = 0
  let mut offset = 0
  for ;; {
    let n = decode_range(src, dst, crc_table, work, pos, offset)
    if n < 0 { return n }
    pos = consumed(work)
    offset += n
    if pos == len { break }
  }
  offset
}

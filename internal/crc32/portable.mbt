// Portable counterpart for targets without inline Wasm. Only the wasm
// release closure is covered by the HOL refinement.

///|
#borrow(table)
fn read_word(table : FixedArray[Byte], i : Int) -> UInt {
  table[i].to_uint() |
  (table[i + 1].to_uint() << 8) |
  (table[i + 2].to_uint() << 16) |
  (table[i + 3].to_uint() << 24)
}

///|
#borrow(table)
fn crc32_init_table_raw(table : FixedArray[Byte], table_len : Int) -> Int {
  if table_len < 8192 {
    return -4
  }
  for i in 0..<2048 {
    let p = 4 * i
    let mut x = if i < 256 { i.reinterpret_as_uint() } else { read_word(table, p - 1024) }
    for _ in 0..<8 {
      x = (x >> 1) ^ ((x & 1) * 0xedb88320)
    }
    for k in 0..<4 {
      table[p + k] = (x >> (8 * k)).to_byte()
    }
  }
  0
}

///|
#borrow(src, table)
fn crc32_update_raw(
  crc : Int,
  src : Bytes,
  off : Int,
  len : Int,
  table : FixedArray[Byte],
) -> Int {
  let mut c = crc.reinterpret_as_uint().lnot()
  for i in off..<(off + len) {
    let j = (c.reinterpret_as_int() ^ src[i].to_int()) & 255
    c = (c >> 8) ^ read_word(table, j * 4)
  }
  c.lnot().reinterpret_as_int()
}

///|
/// Size of the eight little-endian CRC-32 lookup tables in bytes.
pub const TABLE_BYTES : Int = 8192

///|
/// Reusable IEEE CRC-32 table. Updates leave the table unchanged.
struct Table {
  bytes : FixedArray[Byte]
}

///|
/// Initialize the first TABLE_BYTES of caller-owned storage, returning 0.
/// Returns -4 without writing anything when the buffer is too small.
#borrow(table)
pub fn init_table(table : FixedArray[Byte]) -> Int {
  @kernel.crc32_init_table(table)
}

///|
/// Continue a public CRC-32 over src[off:off+len] without allocating.
/// Use seed 0 for a new stream. The table must have been initialized by
/// init_table and left intact. Invalid slice or table bounds abort.
#borrow(src, table)
pub fn update_bytes(
  crc : UInt,
  src : Bytes,
  off : Int,
  len : Int,
  table : FixedArray[Byte],
) -> UInt {
  guard off >= 0 && len >= 0 && off <= src.length() - len &&
    table.length() >= TABLE_BYTES else {
    abort("crc32: invalid slice or short table")
  }
  @kernel.crc32_update(crc.reinterpret_as_int(), src, off, len, table).reinterpret_as_uint()
}

///|
/// Allocate and initialize a table once for repeated calls.
pub fn Table::new() -> Table {
  let bytes = FixedArray::make(TABLE_BYTES, b'\x00')
  ignore(init_table(bytes))
  { bytes, }
}

///|
/// Continue a previous checksum without copying the view.
pub fn Table::update(self : Table, crc : UInt, data : BytesView) -> UInt {
  update_bytes(crc, data.data(), data.start_offset(), data.length(), self.bytes)
}

///|
/// Compute the IEEE CRC-32 of a view using this table.
pub fn Table::checksum(self : Table, data : BytesView) -> UInt {
  self.update(0, data)
}

///|
let default_table : Ref[Table?] = Ref::{ val: None }

///|
fn shared_table() -> Table {
  match default_table.val {
    Some(t) => t
    None => {
      let t = Table::new()
      default_table.val = Some(t)
      t
    }
  }
}

///|
/// Continue a checksum using a lazily cached shared table.
pub fn update(crc : UInt, data : BytesView) -> UInt {
  shared_table().update(crc, data)
}

///|
/// Compute a one-shot IEEE CRC-32 using a lazily cached shared table.
pub fn checksum(data : BytesView) -> UInt {
  shared_table().checksum(data)
}

///|
/// Read-only for the duration of a borrowed linear Wasm kernel call.
#internal(unsafe, "Do not modify the shared lookup table")
#borrow(self)
pub fn Table::borrow_bytes(self : Table) -> FixedArray[Byte] {
  self.bytes
}

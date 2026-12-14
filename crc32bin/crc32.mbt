///|
/// CRC-32 (IEEE 802.3: reflected polynomial 0xEDB88320, register starting
/// at all ones and complemented at the end) of `data`, bit by bit. Both
/// loops carry their state as `for` loop variables.
#export_name("crc32")
pub fn crc32(data : Bytes) -> UInt {
  for i = 0, c = 0xFFFFFFFFU; i < data.length(); {
    let c1 = for k = 0, c = c ^ data[i].to_uint(); k < 8; {
      continue k + 1, if (c & 1) != 0 { (c >> 1) ^ 0xEDB88320U } else { c >> 1 }
    } nobreak {
      c
    }
    continue i + 1, c1
  } nobreak {
    c ^ 0xFFFFFFFFU
  }
}

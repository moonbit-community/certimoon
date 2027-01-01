///|
/// Form interior addresses only for the duration of the borrowed call.
#hol.wat
#borrow(src)
extern "wasm" fn source_ptr(src : Bytes) -> Int =
  #|(func (param i32) (result i32) local.get 0)

///|
#hol.wat
#borrow(dst)
extern "wasm" fn output_ptr(dst : FixedArray[Byte]) -> Int =
  #|(func (param i32) (result i32) local.get 0)

///|
/// After the first block the preceding 32 KiB is contiguous in src.
#hol.wat
#borrow(dict, src)
extern "wasm" fn history_ptr(dict : Bytes, nd : Int, src : Bytes, i : Int) -> Int =
  #|(func (param $dict i32) (param $nd i32) (param $src i32) (param $i i32) (result i32)
  #|  (select (i32.add (local.get $src) (i32.sub (local.get $i) (i32.const 32768)))
  #|    (i32.add (local.get $dict) (select (i32.sub (local.get $nd) (i32.const 32768))
  #|      (i32.const 0) (i32.gt_u (local.get $nd) (i32.const 32768))))
  #|    (local.get $i)))

///|
#hol.wat
extern "wasm" fn history_size(nd : Int, i : Int) -> Int =
  #|(func (param $nd i32) (param $i i32) (result i32)
  #|  (select (local.get $nd) (i32.const 32768)
  #|    (i32.and (i32.eqz (local.get $i)) (i32.lt_u (local.get $nd) (i32.const 32768)))))

///|
/// The first iteration also handles empty input. Both spans have absolute
/// addresses so the block writer can be reused with a sliding window.
#borrow(src, dst, hist, work)
fn blocks(
  src : Bytes, len : Int, dst : FixedArray[Byte], cap : Int, start : Int,
  hist : Bytes, hist_len : Int, mode : Int, work : FixedArray[Byte],
) -> Int {
  let mut i = 0
  let mut pos = start
  for ;; {
    let left = len - i
    let n = block_size(left)
    let size = encode_block(
      history_ptr(hist, hist_len, src, i), history_size(hist_len, i),
      source_ptr(src) + i, n, output_ptr(dst) + pos,
      cap - pos, mode, (n == left).to_int(), work,
    )
    if size < 0 { return size }
    i += n
    pos += size
    if i == len { break }
  }
  pos
}

///|
#borrow(src, dst, dict, work)
pub fn deflate_raw(
  src : Bytes, dst : FixedArray[Byte], mode : Int, dict : Bytes, has_dict : Int,
  work : FixedArray[Byte],
) -> Int {
  let nw = work.length()
  if nw < 64 { return -4 }
  if mode.reinterpret_as_uint() > 2U { return -1 }
  if mode == 1 && nw < 196672 { return -4 }
  if mode == 2 && nw < 360512 { return -4 }
  let cap = dst.length()
  let len = src.length()
  let nd = dict.length()
  let start = begin_frame(dst, cap, 0, 0, work)
  blocks(src, len, dst, cap, start, dict, if has_dict == 0 { 0 } else { nd }, mode, work)
}

///|
#borrow(src, dst, dict, work)
pub fn zlib_deflate(
  src : Bytes, dst : FixedArray[Byte], mode : Int, dict : Bytes, has_dict : Int,
  work : FixedArray[Byte],
) -> Int {
  let nw = work.length()
  if nw < 64 { return -4 }
  if mode.reinterpret_as_uint() > 2U { return -1 }
  if mode == 1 && nw < 196672 { return -4 }
  if mode == 2 && nw < 360512 { return -4 }
  let cap = dst.length()
  let len = src.length()
  let nd = dict.length()
  // All supported modes have zero high bits. Keep the arbitrary-seed
  // checksum ABI in the closure so its existing binary proof applies.
  let off = mode >> 2
  let id = @adler32.adler32_update(off + 1, dict, off, nd)
  let start = begin_frame(dst, cap, if has_dict == 0 { 2 } else { 6 }, id, work)
  if start < 0 { return start }
  let pos = blocks(src, len, dst, cap, start, dict, if has_dict == 0 { 0 } else { nd }, mode, work)
  if pos < 0 { return pos }
  let sum = @adler32.adler32_update(off + 1, src, off, len)
  end_zlib(dst, pos, cap, sum, work)
}

///|
#borrow(src, dst, crc_table, work)
pub fn gzip_deflate(
  src : Bytes, dst : FixedArray[Byte], mode : Int, crc_table : FixedArray[Byte],
  work : FixedArray[Byte],
) -> Int {
  let nw = work.length()
  if nw < 64 { return -4 }
  if crc_table.length() < 8192 { return -4 }
  if mode.reinterpret_as_uint() > 2U { return -1 }
  if mode == 1 && nw < 196672 { return -4 }
  if mode == 2 && nw < 360512 { return -4 }
  let cap = dst.length()
  let len = src.length()
  let start = begin_frame(dst, cap, 10, 0, work)
  if start < 0 { return start }
  let pos = blocks(src, len, dst, cap, start, src, 0, mode, work)
  if pos < 0 { return pos }
  let off = mode >> 2
  let crc = @crc32.crc32_update(off, src, off, len, crc_table)
  end_gzip(dst, pos, cap, crc, len, work)
}

///|
/// Avoid overflow in both the ceiling division and the framed size.
pub fn bound(n : Int, framing : Int) -> Int {
  if n < 0 { return -1 }
  let extra = 5 * (if n == 0 { 1 } else { 1 + (n - 1) / 32768 }) + framing
  if n > 2147483647 - extra { -1 } else { n + extra }
}

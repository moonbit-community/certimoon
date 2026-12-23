///|
/// Allocating convenience path outside the release ABI. Always retry the
/// unconsumed suffix, including the zero-length suffix while finishing.
pub fn collect(
  state : FixedArray[Byte],
  src : Bytes,
  table : FixedArray[Byte],
  action : Int32,
) -> Result[Bytes, Int32] {
  let output = @buffer.Buffer()
  // Avoid allocating a block-sized staging buffer on every tiny push.
  let cap = if action == 0 && src.length() <= 32768 - read(state, 60) {
    read(state, 68) - read(state, 64)
  } else {
    32800
  }
  let dst = FixedArray::make(cap, b'\x00')
  let mut pos = 0
  for ;; {
    let code = deflate_step(
      state,
      src,
      pos,
      src.length() - pos,
      dst,
      0,
      dst.length(),
      table,
      action,
    )
    if code < 0 {
      return Err(code)
    }
    pos += read(state, 0)
    let n = read(state, 4)
    if n > 0 {
      output.write_bytesview(payload(dst)[:n])
    }
    if code != 2 {
      return Ok(output.to_bytes())
    }
  }
}

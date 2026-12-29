///|
let empty = b"\x1f\x8b\x08\x00\x00\xab\xcd\xef\x04\xff\x03\x00\x00\x00\x00\x00\x00\x00\x00\x00"

///|
let abc = b"\x1f\x8b\x08\x1f\x00\xab\xcd\xef\x04\xff\x04\x00\x00xyzf\xff\x00hello\x00\x87\xe1KLJ\x06\x00\xc2A$5\x03\x00\x00\x00"

///|
test "all optional fields, member boundaries and the total output budget" {
  let input = empty + abc + empty + abc + empty
  assert_true(@gzip.decode(input, 6) == Ok(b"abcabc"))
  assert_true(@gzip.decode(input, 90) == Ok(b"abcabc"))
  assert_true(@gzip.decode(input, 5) == Err(OutputFull))
  assert_true(@gzip.decode(empty + empty, 0) == Ok(b""))
  assert_true(@gzip.decode(b"", 0) == Err(Invalid))
  assert_true(@gzip.decode(empty, -1) == Err(OutputFull))
  assert_true(@gzip.decode_prefix(abc, -1) == Err(OutputFull))
  assert_true(@gzip.decode_prefix(abc, 2) == Err(OutputFull))
  for suffix in [b"\x00", b"tail", abc[:28].to_owned()] {
    assert_true(@gzip.decode(abc + suffix, 6) == Err(Invalid))
    assert_true(@gzip.decode_prefix(abc + suffix, 3) ==
      Ok({ output: b"abc", consumed: abc.length() }))
  }
}

///|
test "all cuts and checksum fields" {
  for i in 0..<abc.length() {
    let cut = abc[:i].to_owned()
    assert_true(@gzip.decode(cut, 3) == Err(Invalid))
    assert_true(@gzip.decode_prefix(cut, 3) == Err(Invalid))
    if i > 0 { assert_true(@gzip.decode(empty + cut, 3) == Err(Invalid)) }
  }
  for i in [25, 26, 32, 35, 36, 39] {
    let broken = abc[:i].to_owned() + b"\xfe" + abc[i+1:].to_owned()
    assert_true(@gzip.decode(empty + broken, 3) == Err(ChecksumMismatch))
    assert_true(@gzip.decode_prefix(broken, 3) == Err(ChecksumMismatch))
  }
  for flag in [b"\x20", b"\x40", b"\x80", b"\xff"] {
    let bad = abc[:3].to_owned() + flag + abc[4:].to_owned()
    assert_true(@gzip.decode(bad, 0) == Err(Invalid))
  }
}

///|
test "reusable table and dirty scratch, absolute header offset" {
  let table = @crc32.Table::new()
  let work = FixedArray::make(@gzip.WORKSPACE_BYTES + 3, b'\xaf')
  let dst = FixedArray::make(7, b'.')
  let src = empty + abc + abc
  assert_eq(@gzip.inflate_member_into(src, dst, table, work), 0)
  assert_eq(work[0].to_int(), empty.length())
  assert_eq(@gzip.inflate_into(src, dst, table, work), 6)
  assert_eq(Bytes::from_array(dst[:]), b"abcabc.")
  assert_eq(Bytes::from_array(work[:16]), b"\x64\x00\x00\x00\xc2A$5\x03\x00\x00\x00\x57\x00\x00\x00")
  assert_eq(Bytes::from_array(work[4096:]), b"\xaf\xaf\xaf")
  assert_eq(table.checksum(b"abc"), 0x352441c2)
  let match_only = empty[:10].to_owned() + b"\x03\x02\x00" + Bytes::make(8, b'\x00')
  assert_eq(@gzip.inflate_into(abc + match_only, dst, table, work), @gzip.STATUS_INVALID)
  assert_eq(work[0].to_int(), abc.length())
}

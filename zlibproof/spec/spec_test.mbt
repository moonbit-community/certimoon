///|
test "closed reference theory and constructor provenance" {
  @logic.load()
  let before = @logic.listing_json()
  @compressspec.load()
  for n in @compressspec.names() {
    assert_true(@kernel.hyp(@logic.thm(n)).is_empty(), msg=n)
  }
  @testkit.check_axioms()
  assert_eq(@logic.listing_json(), before)
  let audit = @compressspec.dependencies()
  assert_true(audit.contains("### From compressspec"))
  assert_true(audit.contains("Phase (Header, Tokens)"))
  assert_true(audit.contains("StepResult (Next, Halt)"))
  assert_true(
    audit.contains(
      "DecodeResult (Ok, Invalid, OutputFull, UnsupportedDictionary, Exhausted, NeedDictionary, WrongDictionary, ChecksumMismatch)",
    ),
  )
  for part in audit.split("### From hol_light").drop(1) {
    let outside = part.split("##").collect()[0]
    for
      ctor in [
        "Header", "Tokens", "ZState", "Ok", "OutputFull", "Invalid", "Exhausted",
        "UnsupportedDictionary", "Next", "Halt",
      ] {
      assert_false(outside.split("\n").any(line => line == ctor), msg=ctor)
    }
  }
}

///|
/// Build test data as kernel arguments. No hex, byte array or capacity
/// is ever inserted into the text of a HOL quotation.
fn byte_list(hex : String) -> @kernel.Term raise {
  let bytes : Array[Byte] = []
  if !hex.is_empty() {
    for octet in hex.split(" ") {
      bytes.push(@string.parse_int(octet, radix=16).to_byte())
    }
  }
  bytes_term(@list.List(bytes))
}

///|
fn ok_term(bytes : @kernel.Term, pos : Int32) -> @kernel.Term raise {
  apply_q(q("Ok"), [bytes, num_term(pos)])
}

///|
test "evaluate decoder on stored, fixed, dynamic and framed members" {
  @compressspec.load()
  let conv = decoder_conv()
  let raw = (hex : String, result : @kernel.Term) => {
    check_ground(
      conv,
      apply_q(q("inflate_raw(NONE, 32768)"), [byte_list(hex), num_term(0)]),
      result,
    )
  }
  let prefix = (hex : String, result : @kernel.Term) => {
    check_ground(
      conv,
      apply_q(q("spec_decode_prefix"), [byte_list(hex)]),
      result,
    )
  }
  let into = (hex : String, cap : Int32, result : @kernel.Term) => {
    check_ground(
      conv,
      apply_q(q("spec_decode_into"), [byte_list(hex), num_term(cap)]),
      result,
    )
  }
  let invalid = elab_term(q("Invalid"))
  let full = elab_term(q("OutputFull"))
  let empty_out = byte_list("")
  let four = byte_list("41 41 41 41")
  check_ground(
    conv,
    elab_term(q("readLE([word(128), word(1)], 7, 3)")),
    elab_term(q("SOME(3)")),
  )
  check_ground(
    conv,
    elab_term(q("readLE([word(128)], 7, 2)")),
    elab_term(q("(NONE : Option[Num])")),
  )
  raw("01 00 00 ff ff", ok_term(empty_out, 40))
  raw("03 00", ok_term(empty_out, 10))
  raw("03 fc", ok_term(empty_out, 10))
  check_ground(
    conv,
    apply_q(q("spec_flate_into"), [byte_list("03 fc de ad"), num_term(0)]),
    ok_term(empty_out, 2),
  )
  // A length-three, distance-one match starts in the seed and overlaps O.
  let seeded = (cap : @quote.Quote) => {
    apply_q(q("inflate_raw_seeded([word(65)])"), [
      elab_term(cap),
      num_term(32768),
      byte_list("03 02 00"),
      num_term(0),
    ])
  }
  check_ground(conv, seeded(q("SOME(3)")), ok_term(byte_list("41 41 41"), 22))
  check_ground(conv, seeded(q("SOME(2)")), full)
  raw("07", invalid)
  raw("03 02 00", invalid)
  // Reserved literal/length symbols 286, 287 and distance codes 30, 31.
  for hex in ["1b 03", "1b 07", "73 04 3e", "73 04 7e"] {
    raw(hex, invalid)
  }
  raw("01 00 00 fe ff", invalid)
  // A nonfinal stored block supplies the history for the next fixed block.
  raw("00 01 00 fe ff 41 03 02 00", ok_term(four, 70))
  let run = bytes_term(@list.List(Array::make(259, b'A')))
  raw("73 1c 05 00", ok_term(run, 31))
  raw("73 1c f9 00 00", ok_term(run, 36))
  let dynamic_prefix = "05 c0 81 08 00 00 00 00 20 7f eb "
  raw(dynamic_prefix + "03", ok_term(empty_out, 92))
  raw(dynamic_prefix + "07", ok_term(empty_out, 92))
  raw(dynamic_prefix + "0b", invalid)
  // Repeat codes form the two alphabets. The first literal seeds an
  // overlapping distance-one match of length three.
  let dynamic_match = "0d e0 b7 0d 00 00 0c c3 30 dc c6 ff 9f 92 68 01"
  raw(dynamic_match, ok_term(four, 122))
  let framed = "78 01 " + dynamic_match + " 02 8e 01 05"
  into(framed + " de ad", 4, ok_term(four, 22))
  into(framed, 3, full)
  // Use exact bytes for the regression in which the checksum is zero.
  let zero = bytes_term(
    @list.List(
      Array::makei(257, i => {
        if i == 119 {
          247
        } else if i == 120 {
          248
        } else {
          255
        }
      }),
    ),
  )
  prefix(
    "78 9c fb ff 7f 40 c0 f7 1f 03 63 2f 26 00 00 00 00 00 00",
    ok_term(zero, 19),
  )
  let empty = "78 9c 03 00 00 00 00 01"
  prefix(empty, ok_term(empty_out, 8))
  into(empty, 0, ok_term(empty_out, 8))
  prefix("78 20", elab_term(q("UnsupportedDictionary")))
  prefix("78 9d 03 00 00 00 00 01", invalid)
  let abc = "78 01 01 03 00 fc ff 41 42 43 01 8d 00 c7"
  let ok = ok_term(byte_list("41 42 43"), 14)
  prefix(abc, ok)
  prefix(abc + " 00 de ad", ok)
  into(abc, 3, ok)
  into(abc, 2, full)
  into(abc, 1024, ok)
  let octets = abc.split(" ").map(s => s.to_owned()).collect()
  for n in 0..<octets.length() {
    prefix(octets[:n].to_owned().join(" "), invalid)
  }
  let bad = "78 01 01 03 00 fc ff 41 42 43 01 8d 00 c6"
  prefix(bad, invalid)
  into(bad, 2, full)
  into(bad, 3, invalid)
  // The entire command must be valid before it may claim overflow.
  into("78 01 01 03 00 fc ff 41 42", 0, invalid)
  into("78 9c 03 02 00", 0, invalid)
  let overlap = "78 9c 73 04 02 00 02 8e 01 05"
  into(overlap, 4, ok_term(four, 10))
  into(overlap, 3, full)
  let literal = "78 9c 73 04 00 00 42 00 42"
  into(literal, 1, ok_term(byte_list("41"), 9))
  into(literal, 0, full)
  @testkit.check_axioms()
}

///|
test "tree validity, empty distances and code-length repeat boundaries" {
  @compressspec.load()
  let conv = decoder_conv()
  let check = (expr : @quote.Quote, value : @quote.Quote) => {
    check_ground(conv, elab_term(expr), elab_term(value))
  }
  check(q("valid_distance_tree([1, 1])"), q("true"))
  check(q("valid_distance_tree([1, 1, 1])"), q("false"))
  check(q("valid_distance_tree([2])"), q("false"))
  check(q("valid_distance_tree([0, 0])"), q("true"))
  check(q("decode_symbol([word(0), word(0)], 0, [0, 0], 15)"), q("(0, 0)"))
  check(q("valid_litlen_tree(APPEND([1, 1], REPLICATE(255, 0)))"), q("false"))
  check(q("valid_code_tree(REPLICATE(19, 0))"), q("false"))
  check(q("valid_code_tree(CONS(1, REPLICATE(18, 0)))"), q("false"))
  let tree = elab_term(q("APPEND(REPLICATE(16, 0), [1, 1, 0])"))
  check_ground(
    conv,
    apply_q(q("valid_code_tree"), [tree]),
    elab_term(q("true")),
  )
  // Symbol 16 before the first width is illegal. It may repeat a zero
  // across the split, and the same run must fail if it exceeds the target.
  let expand = (
    size : Int32,
    hex : String,
    widths : @quote.Quote,
    expected : @quote.Quote,
  ) => {
    check_ground(
      conv,
      apply_q(q("expand(1)"), [
        num_term(size),
        tree,
        byte_list(hex),
        num_term(0),
        elab_term(widths),
      ]),
      elab_term(expected),
    )
  }
  let failure = q("(0, (NIL : List[Num]))")
  expand(3, "00", q("(NIL : List[Num])"), failure)
  expand(4, "00", q("[0]"), q("(3, [0, 0, 0, 0])"))
  expand(3, "00", q("[0]"), failure)
  expand(4, "01", q("[5]"), q("(4, [5, 0, 0, 0])"))
  @testkit.check_axioms()
}

///|
test "seeded checksum, crossing and FDICT decision order" {
  @compressspec.load()
  let conv = decoder_conv()
  let dict = byte_list("41 42 43")
  let out = byte_list("41 42 43 41 42 43 41 42")
  let stream = byte_list("78 20 01 8d 00 c7 83 21 00 09 4a 02 10")
  let raw = byte_list("83 21 00")
  check_ground(
    conv,
    elab_term(q("adler32_seed_update(4294967295, NIL)")),
    num_term(917518),
  )
  let flate = (n : Int32) => {
    apply_q(q("spec_flate_dict_into"), [dict, raw, num_term(n)])
  }
  check_ground(conv, flate(8), ok_term(out, 3))
  check_ground(conv, flate(7), elab_term(q("OutputFull")))
  let zlib = (d : @kernel.Term, bytes : @kernel.Term, n : Int32) => {
    apply_q(q("spec_zlib_dict_into"), [d, bytes, num_term(n)])
  }
  let none = elab_term(q("(NONE : Option[List[Word[8]]])"))
  let some = (xs : @kernel.Term) => {
    apply_q(q("(SOME : (List[Word[8]]) -> Option[List[Word[8]]])"), [xs])
  }
  check_ground(
    conv,
    zlib(none, stream, 8),
    elab_term(q("NeedDictionary(26017991)")),
  )
  check_ground(
    conv,
    zlib(some(byte_list("")), stream, 8),
    elab_term(q("WrongDictionary(26017991)")),
  )
  check_ground(conv, zlib(some(dict), stream, 8), ok_term(out, 13))
  check_ground(
    conv,
    zlib(none, byte_list("78 20 01 8d"), 8),
    elab_term(q("Invalid")),
  )
  check_ground(
    conv,
    zlib(none, byte_list("78 9c 03 00 00 00 00 00"), 0),
    elab_term(q("ChecksumMismatch")),
  )
  @testkit.check_axioms()
}

///|
test "gzip reference headers, trailer checks and concatenation" {
  @compressspec.load()
  let conv = decoder_conv()
  let header = "1f 8b 08 1f 00 00 00 00 00 ff 01 00 41 62 00 63 00"
  let fixed = "1f 8b 08 00 00 00 00 00 00 ff"
  let payload = "73 04 00 8b 9e d9 d3 01 00 00 00"
  let a = header + " 06 a2 " + payload
  let pair = byte_list(fixed + " " + payload + " " + a)
  let check = (
    head : @quote.Quote,
    bytes : @kernel.Term,
    n : Int32,
    value : @quote.Quote,
  ) => check_ground(conv, apply_q(head, [bytes, num_term(n)]), elab_term(value))
  let parse = q("gzip_parse_header")
  let one_member = q("spec_gzip_member_into")
  let into = q("spec_gzip_into")
  check(parse, pair, 21, q("Ok(NIL, 40)"))
  check(parse, byte_list(header + " 06"), 0, q("Invalid"))
  check(parse, byte_list(header + " 07 a2"), 0, q("ChecksumMismatch"))
  check(one_member, pair, 1, q("Ok([word(65)], 21)"))
  check(into, pair, 2, q("Ok([word(65), word(65)], 51)"))
  check(into, pair, 1, q("OutputFull"))
  check(into, byte_list(""), 0, q("Invalid"))
  check(into, byte_list(a + " 00"), 1, q("Invalid"))
  for tail in ["8a 9e d9 d3 01 00 00 00", "8b 9e d9 d3 02 00 00 00"] {
    let bad = byte_list(fixed + " 73 04 00 " + tail)
    check(one_member, bad, 1, q("ChecksumMismatch"))
  }
  // Standard CRC-32/ISO-HDLC check value: crc32("123456789") = 0xCBF43926
  check_ground(
    conv,
    apply_q(q("crc32"), [byte_list("31 32 33 34 35 36 37 38 39")]),
    elab_term(q("(word(3421780262) : Word[32])")),
  )
  @testkit.check_axioms()
}

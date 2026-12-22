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
      assert_false(outside.contains("\n\{ctor}\n"), msg=ctor)
    }
  }
}

///|
fn byte_list(hex : String) -> String raise {
  let words = []
  if !hex.is_empty() {
    for octet in hex.split(" ") {
      words.push("word(\{@string.parse_int(octet, radix=16)})")
    }
  }
  if words.is_empty() {
    "(NIL : List[Word[8]])"
  } else {
    "([" + words.join(",") + "] : List[Word[8]])"
  }
}

///|
/// Check the precise equality the conversion proved, including the
/// available output bytes and first unconsumed position.
fn check_value(conv : @equal.Conv, expr : String, value : String) -> Unit raise {
  let lhs = @logic.tm(expr)
  let th = conv(lhs)
  let (original, actual) = @kernel.dest_eq(@kernel.concl(th))
  assert_true(@kernel.hyp(th).is_empty())
  assert_true(@basics.aconv(original, lhs))
  if !@basics.aconv(actual, @logic.tm(value)) {
    fail(expr + " evaluated to " + @logic.show(actual) + ", expected " + value)
  }
}

///|
test "evaluate decoder on stored, fixed, dynamic and framed members" {
  @compressspec.load()
  let conv = decoder_conv()
  let check = (expr : String, value : String) => check_value(conv, expr, value)
  let raw = (hex : String, result : String) => {
    check("inflate_raw(NONE, 32768, \{byte_list(hex)}, 0)", result)
  }
  let prefix = (hex : String, result : String) => {
    check("spec_decode_prefix(\{byte_list(hex)})", result)
  }
  let into = (hex : String, cap : Int32, result : String) => {
    check("spec_decode_into(\{byte_list(hex)}, \{cap})", result)
  }
  check("readLE([word(128), word(1)], 7, 3)", "SOME(3)")
  check("readLE([word(128)], 7, 2)", "(NONE : Option[Num])")
  raw("01 00 00 ff ff", "Ok(NIL, 40)")
  raw("03 00", "Ok(NIL, 10)")
  raw("03 fc", "Ok(NIL, 10)")
  check("spec_flate_into(\{byte_list("03 fc de ad")},0)", "Ok(NIL,2)")
  // A length-three, distance-one match starts in the seed and overlaps O.
  let seeded = "inflate_raw_seeded([word(65)],SOME"
  let stream = byte_list("03 02 00")
  check("\{seeded}(3),32768,\{stream},0)", "Ok([word(65),word(65),word(65)],22)")
  check("\{seeded}(2),32768,\{stream},0)", "OutputFull")
  raw("07", "Invalid")
  raw("03 02 00", "Invalid")
  // Reserved literal/length symbols 286, 287 and distance codes 30, 31.
  for hex in ["1b 03", "1b 07", "73 04 3e", "73 04 7e"] {
    raw(hex, "Invalid")
  }
  raw("01 00 00 fe ff", "Invalid")
  // A nonfinal stored block supplies the history for the next fixed block.
  raw(
    "00 01 00 fe ff 41 03 02 00", "Ok([word(65), word(65), word(65), word(65)], 70)",
  )
  let run = Array::make(259, "word(65)").join(",")
  raw("73 1c 05 00", "Ok([\{run}], 31)")
  raw("73 1c f9 00 00", "Ok([\{run}], 36)")
  let dynamic_prefix = "05 c0 81 08 00 00 00 00 20 7f eb "
  raw(dynamic_prefix + "03", "Ok(NIL, 92)")
  raw(dynamic_prefix + "07", "Ok(NIL, 92)")
  raw(dynamic_prefix + "0b", "Invalid")
  // Repeat codes form the two alphabets. The first literal seeds an
  // overlapping distance-one match of length three.
  let dynamic_match = "0d e0 b7 0d 00 00 0c c3 30 dc c6 ff 9f 92 68 01"
  raw(dynamic_match, "Ok([word(65), word(65), word(65), word(65)], 122)")
  let framed = "78 01 " + dynamic_match + " 02 8e 01 05"
  into(framed + " de ad", 4, "Ok([word(65), word(65), word(65), word(65)], 22)")
  into(framed, 3, "OutputFull")
  // Use exact bytes for the regression in which the checksum is zero.
  let zero = Array::makei(257, i => {
    if i == 119 {
      "word(247)"
    } else if i == 120 {
      "word(248)"
    } else {
      "word(255)"
    }
  }).join(",")
  prefix(
    "78 9c fb ff 7f 40 c0 f7 1f 03 63 2f 26 00 00 00 00 00 00",
    "Ok([\{zero}], 19)",
  )
  let empty = "78 9c 03 00 00 00 00 01"
  prefix(empty, "Ok(NIL, 8)")
  into(empty, 0, "Ok(NIL, 8)")
  prefix("78 20", "UnsupportedDictionary")
  prefix("78 9d 03 00 00 00 00 01", "Invalid")
  let abc = "78 01 01 03 00 fc ff 41 42 43 01 8d 00 c7"
  let ok = "Ok([word(65), word(66), word(67)], 14)"
  prefix(abc, ok)
  prefix(abc + " 00 de ad", ok)
  into(abc, 3, ok)
  into(abc, 2, "OutputFull")
  into(abc, 1024, ok)
  let octets = abc.split(" ").map(s => s.to_owned()).collect()
  for n in 0..<octets.length() {
    prefix(octets[:n].to_owned().join(" "), "Invalid")
  }
  let bad = "78 01 01 03 00 fc ff 41 42 43 01 8d 00 c6"
  prefix(bad, "Invalid")
  into(bad, 2, "OutputFull")
  into(bad, 3, "Invalid")
  // The entire command must be valid before it may claim overflow.
  into("78 01 01 03 00 fc ff 41 42", 0, "Invalid")
  into("78 9c 03 02 00", 0, "Invalid")
  let overlap = "78 9c 73 04 02 00 02 8e 01 05"
  into(overlap, 4, "Ok([word(65), word(65), word(65), word(65)], 10)")
  into(overlap, 3, "OutputFull")
  let literal = "78 9c 73 04 00 00 42 00 42"
  into(literal, 1, "Ok([word(65)], 9)")
  into(literal, 0, "OutputFull")
  @testkit.check_axioms()
}

///|
test "tree validity, empty distances and code-length repeat boundaries" {
  @compressspec.load()
  let conv = decoder_conv()
  let check = (expr : String, value : String) => check_value(conv, expr, value)
  check("valid_distance_tree([1, 1])", "true")
  check("valid_distance_tree([1, 1, 1])", "false")
  check("valid_distance_tree([2])", "false")
  check("valid_distance_tree([0, 0])", "true")
  check("decode_symbol([word(0), word(0)], 0, [0, 0], 15)", "(0, 0)")
  check("valid_litlen_tree(APPEND([1, 1], REPLICATE(255, 0)))", "false")
  check("valid_code_tree(REPLICATE(19, 0))", "false")
  check("valid_code_tree(CONS(1, REPLICATE(18, 0)))", "false")
  let tree = "APPEND(REPLICATE(16, 0), [1, 1, 0])"
  check("valid_code_tree(\{tree})", "true")
  // Symbol 16 before the first width is illegal. It may repeat a zero
  // across the split, and the same run must fail if it exceeds the target.
  check("expand(1, 3, \{tree}, [word(0)], 0, NIL)", "(0, (NIL : List[Num]))")
  check("expand(1, 4, \{tree}, [word(0)], 0, [0])", "(3, [0, 0, 0, 0])")
  check("expand(1, 3, \{tree}, [word(0)], 0, [0])", "(0, (NIL : List[Num]))")
  check("expand(1, 4, \{tree}, [word(1)], 0, [5])", "(4, [5, 0, 0, 0])")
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
  check_value(conv, "adler32_seed_update(4294967295,NIL)", "917518")
  check_value(conv, "spec_flate_dict_into(\{dict},\{raw},8)", "Ok(\{out},3)")
  check_value(conv, "spec_flate_dict_into(\{dict},\{raw},7)", "OutputFull")
  check_value(conv, "spec_zlib_dict_into(NONE,\{stream},8)", "NeedDictionary(26017991)")
  check_value(conv, "spec_zlib_dict_into(SOME(NIL),\{stream},8)", "WrongDictionary(26017991)")
  check_value(conv, "spec_zlib_dict_into(SOME(\{dict}),\{stream},8)", "Ok(\{out},13)")
  check_value(conv, "spec_zlib_dict_into(NONE,\{byte_list("78 20 01 8d")},8)", "Invalid")
  check_value(conv, "spec_zlib_dict_into(NONE,\{byte_list("78 9c 03 00 00 00 00 00")},0)", "ChecksumMismatch")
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
  let check = (expr : String, value : String) => check_value(conv, expr, value)
  check("gzip_parse_header(\{pair},21)", "Ok(NIL,40)")
  check("gzip_parse_header(\{byte_list(header + " 06")},0)", "Invalid")
  check("gzip_parse_header(\{byte_list(header + " 07 a2")},0)", "ChecksumMismatch")
  check("spec_gzip_member_into(\{pair},1)", "Ok([word(65)],21)")
  check("spec_gzip_into(\{pair},2)", "Ok([word(65),word(65)],51)")
  check("spec_gzip_into(\{pair},1)", "OutputFull")
  check("spec_gzip_into(NIL,0)", "Invalid")
  check("spec_gzip_into(\{byte_list(a + " 00")},1)", "Invalid")
  for tail in ["8a 9e d9 d3 01 00 00 00", "8b 9e d9 d3 02 00 00 00"] {
    let bad = byte_list(fixed + " 73 04 00 " + tail)
    check("spec_gzip_member_into(\{bad},1)", "ChecksumMismatch")
  }
  @testkit.check_axioms()
}

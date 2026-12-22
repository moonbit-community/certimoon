///|
fn define_zlib() -> Unit raise {
  def("zbyte", "zbyte((input : \{bs}), i) == val(EL(i, input))")
  def(
    "zheader_valid",
    (
      #|zheader_valid(input) ==
      #|  (2 <= LENGTH(input) && MOD(zbyte(input, 0), 16) == 8 && DIV(zbyte(input, 0), 16) <= 7 &&
      #|   MOD(256 * zbyte(input, 0) + zbyte(input, 1), 31) == 0)
    ),
  )
  def("zwindow", "zwindow(input) == EXP(2, DIV(zbyte(input, 0), 16) + 8)")
  def(
    "has_dictionary", "has_dictionary(input) == (MOD(DIV(zbyte(input, 1), 32), 2) == 1)",
  )
  def(
    "adler_trailer",
    (
      #|adler_trailer(input, i) ==
      #|  16777216 * zbyte(input, i) + 65536 * zbyte(input, i + 1) + 256 * zbyte(input, i + 2) + zbyte(input, i + 3)
    ),
  )
  def(
    "check_trailer",
    (
      #|check_trailer(input, out, i) ==
      #|  (if i + 4 <= LENGTH(input) && adler_trailer(input, i) == adler32(out) {
      #|    Ok(out, i + 4)
      #|  } else { Invalid })
    ),
  )
  prim(
    "finish_member",
    (
      #|finish_member(Ok(out, p), input) == check_trailer(input, out, DIV(p + 7, 8)) &&
      #|finish_member(Invalid, input) == Invalid &&
      #|finish_member(OutputFull, input) == OutputFull &&
      #|finish_member(UnsupportedDictionary, input) == UnsupportedDictionary &&
      #|finish_member(Exhausted, input) == Exhausted &&
      #|finish_member(NeedDictionary(id), input) == Invalid &&
      #|finish_member(WrongDictionary(id), input) == Invalid &&
      #|finish_member(ChecksumMismatch, input) == Invalid
    ),
    on="decodeResult",
  )
  def(
    "decode",
    (
      #|decode(limit, input) ==
      #|  (if !zheader_valid(input) { Invalid } else {
      #|    if has_dictionary(input) { UnsupportedDictionary } else {
      #|      finish_member(inflate_raw(limit, zwindow(input), input, 16), input) } })
    ),
  )
  def("spec_decode_prefix", "spec_decode_prefix(input) == decode(NONE, input)")
  def(
    "spec_decode_into", "spec_decode_into(input, cap) == decode(SOME(cap), input)",
  )
}

///|
fn define_zlib_dict() -> Unit raise {
  def(
    "check_dict_trailer",
    (
      #|check_dict_trailer(input,out,i) ==
      #| (if !(i+4 <= LENGTH(input)) { Invalid } else {
      #|   if adler_trailer(input,i) == adler32(out) { Ok(out,i+4) } else { ChecksumMismatch } })
    ),
  )
  prim(
    "finish_dict",
    (
      #|finish_dict(Ok(out,i),input) == check_dict_trailer(input,out,i) &&
      #|finish_dict(Invalid,input) == Invalid &&
      #|finish_dict(OutputFull,input) == OutputFull &&
      #|finish_dict(UnsupportedDictionary,input) == Invalid &&
      #|finish_dict(Exhausted,input) == Invalid &&
      #|finish_dict(NeedDictionary(id),input) == Invalid &&
      #|finish_dict(WrongDictionary(id),input) == Invalid &&
      #|finish_dict(ChecksumMismatch,input) == Invalid
    ),
    on="decodeResult",
  )
  def(
    "dict_payload",
    "dict_payload(dict,input,cap,start) == finish_dict(finish_flate(inflate_raw_seeded(dict,SOME(cap),zwindow(input),input,8*start)),input)",
  )
  prim(
    "dict_request",
    (
      #|dict_request(NONE,input,cap) == NeedDictionary(adler_trailer(input,2)) &&
      #|dict_request(SOME(dict),input,cap) ==
      #| (if adler_trailer(input,2) == adler32(dict) { dict_payload(dict,input,cap,6) }
      #|  else { WrongDictionary(adler_trailer(input,2)) })
    ),
    on="option",
  )
  def(
    "spec_zlib_dict_into",
    (
      #|spec_zlib_dict_into(dict_opt,input,cap) ==
      #| (if !zheader_valid(input) { Invalid } else {
      #|  if !has_dictionary(input) { dict_payload(NIL,input,cap,2) } else {
      #|  if LENGTH(input) < 6 { Invalid } else { dict_request(dict_opt,input,cap) } } })
    ),
    doc="DICTID covers the entire supplied dictionary. Every match is separately limited by the CINFO window.",
  )
}

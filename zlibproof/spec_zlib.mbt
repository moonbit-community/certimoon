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
      #|finish_member(Exhausted, input) == Exhausted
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

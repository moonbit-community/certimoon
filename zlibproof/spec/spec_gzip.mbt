// RFC 1952. All cursors are absolute byte positions in the original list.
// Zero is an invalid end for every nonempty header component.

///|
fn define_gzip() -> Unit raise {
  def_q(
    "gzip_flag",
    q(
      (
        #|gzip_flag(input, p, mask) ==
        #|  !(word_and((word(zbyte(input, p + 3)) : Word[32]), word(mask)) == word(0))
      ),
    ),
  )
  def_q(
    "gzip_le16",
    q("gzip_le16(input, i) == zbyte(input, i) + 256 * zbyte(input, i + 1)"),
  )
  def_q(
    "gzip_le32",
    q(
      (
        #|gzip_le32((input : List[Word[8]]), i) == deserialise_i32(take(4, drop(i, input)))
      ),
    ),
    doc="A little-endian 32-bit word. Both loads are guarded by the complete eight-byte trailer check.",
  )
  def_q(
    "gzip_fixed",
    q(
      (
        #|gzip_fixed(input, p) ==
        #| (if !(p + 10 <= LENGTH(input)) { 0 } else if !(zbyte(input, p) == 31) { 0 }
        #|  else if !(zbyte(input, p + 1) == 139) { 0 } else if !(zbyte(input, p + 2) == 8) { 0 }
        #|  else if !(zbyte(input, p + 3) < 32) { 0 }
        #|  else if !gzip_flag(input, p, 4) { p + 10 }
        #|  else if !(p + 12 <= LENGTH(input)) { 0 }
        #|  else if p + 12 + gzip_le16(input, p + 10) <= LENGTH(input) {
        #|    p + 12 + gzip_le16(input, p + 10) } else { 0 })
      ),
    ),
  )
  prim_q(
    "gzip_nul",
    q(
      (
        #|gzip_nul(0, (input : List[Word[8]]), i) == 0 &&
        #|gzip_nul(SUC(n), input, i) ==
        #| (if zbyte(input, i) == 0 { i + 1 } else { gzip_nul(n, input, i + 1) })
      ),
    ),
  )
  def_q(
    "gzip_string",
    q(
      (
        #|gzip_string(input, p, i, mask) ==
        #|  (if i ==
        #|  0 { 0 } else if gzip_flag(input, p,
        #|  mask) { gzip_nul(LENGTH(input) - i, input, i) } else { i })
      ),
    ),
  )
  def_q(
    "gzip_name",
    q("gzip_name(input, p) == gzip_string(input, p, gzip_fixed(input, p), 8)"),
  )
  def_q(
    "gzip_comment",
    q(
      "gzip_comment(input, p) == gzip_string(input, p, gzip_name(input, p), 16)",
    ),
  )
  def_q(
    "gzip_count",
    q(
      "gzip_count(input, p, i) == (if gzip_flag(input, p, 2) { i - p } else { 0 })",
    ),
  )
  def_q(
    "gzip_hcrc",
    q(
      (
        #|gzip_hcrc((input : List[Word[8]]), p, n) ==
        #|  word_and(crc32(take(n, drop(p, input))), word(65535))
      ),
    ),
  )
  def_q(
    "gzip_checked",
    q(
      (
        #|gzip_checked(input, p, i, n) ==
        #| (if i == 0 { Invalid } else if n == 0 { Ok(NIL, i) }
        #|  else if !(i + 2 <= LENGTH(input)) { Invalid }
        #|  else if word(gzip_le16(input, i)) == gzip_hcrc(input, p, n) { Ok(NIL, i + 2) }
        #|  else { ChecksumMismatch })
      ),
    ),
  )
  def_q(
    "gzip_parse_header",
    q(
      (
        #|gzip_parse_header(input, p) ==
        #|  gzip_checked(input, p, gzip_comment(input, p),
        #|  gzip_count(input, p, gzip_comment(input, p)))
      ),
    ),
    doc="Skip FTEXT, MTIME, XFL and OS. Check FEXTRA, FNAME, FCOMMENT and then FHCRC in wire order. Ok carries the absolute payload offset.",
  )
  def_q(
    "gzip_trailer",
    q(
      (
        #|gzip_trailer(input, out, i) ==
        #| (if !(i + 8 <= LENGTH(input)) { Invalid }
        #|  else if crc32(out) == gzip_le32(input, i) && word(LENGTH(out)) == gzip_le32(input, i + 4) {
        #|    Ok(out, i + 8) } else { ChecksumMismatch })
      ),
    ),
  )
  prim_q(
    "gzip_finish",
    q(
      (
        #|gzip_finish(Ok(out, k), input) == gzip_trailer(input, out, k) &&
        #|  gzip_finish(Invalid, input) == Invalid &&
        #|  gzip_finish(OutputFull, input) == OutputFull &&
        #|  gzip_finish(Exhausted, input) == Exhausted &&
        #|  gzip_finish(UnsupportedDictionary, input) == UnsupportedDictionary &&
        #|  gzip_finish(NeedDictionary(id), input) == NeedDictionary(id) &&
        #|  gzip_finish(WrongDictionary(id), input) == WrongDictionary(id) &&
        #|  gzip_finish(ChecksumMismatch, input) == ChecksumMismatch
      ),
    ),
    on="decodeResult",
  )
  prim_q(
    "gzip_body",
    q(
      (
        #|gzip_body(Ok(out, k), limit, input) ==
        #|  gzip_finish(finish_flate(inflate_raw(limit, 32768, input, 8 * k)), input) &&
        #|  gzip_body(Invalid, limit, input) == Invalid &&
        #|  gzip_body(OutputFull, limit, input) == OutputFull &&
        #|  gzip_body(Exhausted, limit, input) == Exhausted &&
        #|  gzip_body(UnsupportedDictionary, limit, input) == UnsupportedDictionary &&
        #|  gzip_body(NeedDictionary(id), limit, input) == NeedDictionary(id) &&
        #|  gzip_body(WrongDictionary(id), limit, input) == WrongDictionary(id) &&
        #|  gzip_body(ChecksumMismatch, limit, input) == ChecksumMismatch
      ),
    ),
    on="decodeResult",
  )
  def_q(
    "gzip_member_at",
    q(
      (
        #|gzip_member_at(limit, input, p) ==
        #|  gzip_body(gzip_parse_header(input, p), limit, input)
      ),
    ),
  )
  def_q(
    "spec_gzip_member",
    q("spec_gzip_member(input) == gzip_member_at(NONE, input, 0)"),
  )
  def_q(
    "spec_gzip_member_into",
    q(
      "spec_gzip_member_into(input, cap) == gzip_member_at(SOME(cap), input, 0)",
    ),
  )
  lift_gzip_remaining()
  lift_gzip_prepend()
  lift_gzip_join()
  prim_q(
    "gzip_walk",
    q(
      (
        #|gzip_walk(0, (limit : Option[Num]), (input : List[Word[8]]), p) == Invalid &&
        #|gzip_walk(SUC(n), limit, input, p) ==
        #| gzip_join(gzip_member_at(limit, input, p), LENGTH(input), limit,
        #|   (budget : Option[Num]) => (next : Num) => gzip_walk(n, budget, input, next))
      ),
    ),
    doc="Each step starts with empty history and a fresh CRC. Only the remaining capacity and the absolute input cursor are passed to the next member.",
  )
  def_q(
    "spec_gzip",
    q("spec_gzip(input) == gzip_walk(SUC(LENGTH(input)), NONE, input, 0)"),
  )
  def_q(
    "spec_gzip_into",
    q(
      (
        #|spec_gzip_into(input, cap) == gzip_walk(SUC(LENGTH(input)), SOME(cap), input, 0)
      ),
    ),
    doc="At least one member is required. Success consumes the entire input, including the last ISIZE word.",
  )
}

// RFC 1952. All cursors are absolute byte positions in the original list.
// Zero is an invalid end for every nonempty header component.

///|
fn define_gzip() -> Unit raise {
  def("gzip_flag",
    "gzip_flag(input,p,mask) == !(word_and((word(zbyte(input,p+3)) : Word[32]),word(mask)) == word(0))")
  def("gzip_le16","gzip_le16(input,i) == zbyte(input,i)+256*zbyte(input,i+1)")
  def("gzip_le32",
    "gzip_le32((input : \{bs}),i) == deserialise_i32(take(4,drop(i,input)))",
    doc="A little-endian 32-bit word. Both loads are guarded by the complete eight-byte trailer check.")
  def("gzip_fixed",
    (
      #|gzip_fixed(input,p) ==
      #| (if !(p+10 <= LENGTH(input)) { 0 } else if !(zbyte(input,p) == 31) { 0 }
      #|  else if !(zbyte(input,p+1) == 139) { 0 } else if !(zbyte(input,p+2) == 8) { 0 }
      #|  else if !(zbyte(input,p+3) < 32) { 0 }
      #|  else if !gzip_flag(input,p,4) { p+10 }
      #|  else if !(p+12 <= LENGTH(input)) { 0 }
      #|  else if p+12+gzip_le16(input,p+10) <= LENGTH(input) {
      #|    p+12+gzip_le16(input,p+10) } else { 0 })
    ))
  prim("gzip_nul",
    (
      $|gzip_nul(0,(input : \{bs}),i) == 0 &&
      #|gzip_nul(SUC(n),input,i) ==
      #| (if zbyte(input,i) == 0 { i+1 } else { gzip_nul(n,input,i+1) })
    ))
  def("gzip_string",
    "gzip_string(input,p,i,mask) == (if i == 0 { 0 } else if gzip_flag(input,p,mask) { gzip_nul(LENGTH(input)-i,input,i) } else { i })")
  def("gzip_name","gzip_name(input,p) == gzip_string(input,p,gzip_fixed(input,p),8)")
  def("gzip_comment","gzip_comment(input,p) == gzip_string(input,p,gzip_name(input,p),16)")
  def("gzip_count","gzip_count(input,p,i) == (if gzip_flag(input,p,2) { i-p } else { 0 })")
  def("gzip_hcrc",
    "gzip_hcrc((input : \{bs}),p,n) == word_and(crc32(take(n,drop(p,input))),word(65535))")
  def("gzip_checked",
    (
      #|gzip_checked(input,p,i,n) ==
      #| (if i == 0 { Invalid } else if n == 0 { Ok(NIL,i) }
      #|  else if !(i+2 <= LENGTH(input)) { Invalid }
      #|  else if word(gzip_le16(input,i)) == gzip_hcrc(input,p,n) { Ok(NIL,i+2) }
      #|  else { ChecksumMismatch })
    ))
  def("gzip_parse_header",
    "gzip_parse_header(input,p) == gzip_checked(input,p,gzip_comment(input,p),gzip_count(input,p,gzip_comment(input,p)))",
    doc="Skip FTEXT, MTIME, XFL and OS. Check FEXTRA, FNAME, FCOMMENT and then FHCRC in wire order. Ok carries the absolute payload offset.")
  def("gzip_trailer",
    (
      #|gzip_trailer(input,out,i) ==
      #| (if !(i+8 <= LENGTH(input)) { Invalid }
      #|  else if crc32(out) == gzip_le32(input,i) && word(LENGTH(out)) == gzip_le32(input,i+4) {
      #|    Ok(out,i+8) } else { ChecksumMismatch })
    ))
  gzip_cases("gzip_finish", "input", "gzip_trailer(input,out,k)")
  gzip_cases("gzip_body", "limit,input",
    "gzip_finish(finish_flate(inflate_raw(limit,32768,input,8*k)),input)")
  def("gzip_member_at",
    "gzip_member_at(limit,input,p) == gzip_body(gzip_parse_header(input,p),limit,input)")
  def("spec_gzip_member","spec_gzip_member(input) == gzip_member_at(NONE,input,0)")
  def("spec_gzip_member_into","spec_gzip_member_into(input,cap) == gzip_member_at(SOME(cap),input,0)")
  prim("gzip_remaining",
    "gzip_remaining(NONE,(n : Num)) == NONE && gzip_remaining(SOME(cap),n) == SOME(cap-n)",on="option")
  gzip_cases("gzip_prepend","prefix","Ok(APPEND(prefix,out),k)")
  gzip_cases("gzip_join","len,limit,run",
    "(if k == len { Ok(out,k) } else { gzip_prepend((run : (Option[Num],Num) -> DecodeResult)(gzip_remaining(limit,LENGTH(out)),k),out) })")
  prim("gzip_walk",
    (
      $|gzip_walk(0,(limit : Option[Num]),(input : \{bs}),p) == Invalid &&
      #|gzip_walk(SUC(n),limit,input,p) ==
      #| gzip_join(gzip_member_at(limit,input,p),LENGTH(input),limit,
      #|   (budget : Option[Num]) => (next : Num) => gzip_walk(n,budget,input,next))
    ),doc="Each step starts with empty history and a fresh CRC. Only the remaining capacity and the absolute input cursor are passed to the next member.")
  def("spec_gzip","spec_gzip(input) == gzip_walk(SUC(LENGTH(input)),NONE,input,0)")
  def("spec_gzip_into","spec_gzip_into(input,cap) == gzip_walk(SUC(LENGTH(input)),SOME(cap),input,0)",
    doc="At least one member is required. Success consumes the entire input, including the last ISIZE word.")
}

///|
/// Bind successful results and propagate any failure unchanged.
fn gzip_cases(name : String, args : String, success : String) -> Unit raise {
  let terms = ["\{name}(Ok(out,k),\{args}) == \{success}"]
  for tag in ["Invalid","OutputFull","Exhausted","UnsupportedDictionary",
    "NeedDictionary(id)","WrongDictionary(id)","ChecksumMismatch"] {
    terms.push("\{name}(\{tag},\{args}) == \{tag}")
  }
  prim(name,terms.join(" && "),on="decodeResult")
}

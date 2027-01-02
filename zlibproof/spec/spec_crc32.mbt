// The CRC-32 checksum (IEEE 802.3, as zlib, PNG and gzip compute it),
// defined bit by bit: reflected polynomial 0xEDB88320, register starting
// at all ones and complemented at the end.

///|
fn define_crc32() -> Unit raise {
  def_q(
    "crc_bit",
    q(
      (
        #|crc_bit((c : Word[32])) ==
        #|  (if bit(0, c) { word_xor(word_ushr(c, 1), (word(3988292384) : Word[32])) }
        #|   else { word_ushr(c, 1) })
      ),
    ),
  )
  prim_q(
    "crc_bits",
    q(
      (
        #|crc_bits(0, (c : Word[32])) == c &&
        #|  crc_bits(SUC(n), c) == crc_bits(n, crc_bit(c))
      ),
    ),
  )
  def_q(
    "crc_byte",
    q(
      "crc_byte((c : Word[32]), (b : Word[8])) == crc_bits(8, word_xor(c, word_zx(b)))",
    ),
  )
  prim_q(
    "crc_upd",
    q(
      (
        #|crc_upd((c : Word[32]), (NIL : List[Word[8]])) == c &&
        #|  crc_upd(c, CONS(b, bs)) == crc_upd(crc_byte(c, b), bs)
      ),
    ),
    on="list",
  )
  def_q(
    "crc32",
    q("crc32((bs : List[Word[8]])) == word_not(crc_upd(word_not(word(0)), bs))"),
  )
}

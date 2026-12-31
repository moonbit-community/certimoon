// RFC 1950. The accumulators are mathematical naturals, including when
// testing a chunk independently of the seed unpacking rules.

///|
#hol.spec
pub fn adler_chunk(
  input : @list.List[Byte],
  a : @hol_model.Nat,
  b : @hol_model.Nat,
) -> (@hol_model.Nat, @hol_model.Nat) {
  match input {
    Empty => (a, b)
    More(x, tail=xs) =>
      adler_chunk(
        xs,
        (a + @hol_model.byte_val(x)) % @hol_model.nat(65521),
        (b + (a + @hol_model.byte_val(x)) % @hol_model.nat(65521)) %
        @hol_model.nat(65521),
      )
  }
}

///|
#hol.spec
pub fn adler32(xs : @list.List[Byte]) -> @hol_model.Nat {
  @hol_model.nat(65536) *
  adler_chunk(xs, @hol_model.nat(1), @hol_model.nat(0)).1 +
  adler_chunk(xs, @hol_model.nat(1), @hol_model.nat(0)).0
}

///|
#hol.spec
pub fn adler_lo(seed : @hol_model.Nat) -> @hol_model.Nat {
  seed % @hol_model.nat(65536) % @hol_model.nat(65521)
}

///|
#hol.spec
pub fn adler_hi(seed : @hol_model.Nat) -> @hol_model.Nat {
  seed / @hol_model.nat(65536) % @hol_model.nat(65521)
}

///|
#hol.spec
pub fn adler32_seed_update(
  seed : @hol_model.Nat,
  xs : @list.List[Byte],
) -> @hol_model.Nat {
  @hol_model.nat(65536) * adler_chunk(xs, adler_lo(seed), adler_hi(seed)).1 +
  adler_chunk(xs, adler_lo(seed), adler_hi(seed)).0
}

///|
#hol.spec
pub fn in_bits(
  input : @list.List[Byte],
  p : @hol_model.Nat,
  k : @hol_model.Nat,
) -> Bool {
  p + k <= @hol_model.nat(8) * @hol_model.list_length(input)
}

///|
#hol.spec
pub fn align_byte(p : @hol_model.Nat) -> @hol_model.Nat {
  @hol_model.nat(8) * ((p + @hol_model.nat(7)) / @hol_model.nat(8))
}

///|
#hol.spec
pub fn symbol_at(
  lens : @list.List[@hol_model.Nat],
  d : @hol_model.Nat,
  rank : @hol_model.Nat,
  i : @hol_model.Nat,
) -> @hol_model.Nat {
  match lens {
    Empty => i
    More(x, tail=xs) =>
      if x == d && rank == @hol_model.nat(0) {
        i
      } else {
        symbol_at(
          xs,
          d,
          if x == d {
            rank - @hol_model.nat(1)
          } else {
            rank
          },
          i + @hol_model.nat(1),
        )
      }
  }
}

///|
#hol.spec
pub fn length_formula(i : @hol_model.Nat) -> (@hol_model.Nat, @hol_model.Nat) {
  if i < @hol_model.nat(8) {
    (@hol_model.nat(3) + i, @hol_model.nat(0))
  } else if i == @hol_model.nat(28) {
    (@hol_model.nat(258), @hol_model.nat(0))
  } else {
    (
      @hol_model.nat(3) +
      (@hol_model.nat(4) + i % @hol_model.nat(4)) *
      @hol_model.nat_pow(
        @hol_model.nat(2),
        i / @hol_model.nat(4) - @hol_model.nat(1),
      ),
      i / @hol_model.nat(4) - @hol_model.nat(1),
    )
  }
}

///|
#hol.spec
pub fn distance_formula(i : @hol_model.Nat) -> (@hol_model.Nat, @hol_model.Nat) {
  if i < @hol_model.nat(4) {
    (@hol_model.nat(1) + i, @hol_model.nat(0))
  } else {
    (
      @hol_model.nat(1) +
      (@hol_model.nat(2) + i % @hol_model.nat(2)) *
      @hol_model.nat_pow(
        @hol_model.nat(2),
        i / @hol_model.nat(2) - @hol_model.nat(1),
      ),
      i / @hol_model.nat(2) - @hol_model.nat(1),
    )
  }
}

///|
#hol.spec
pub fn cl_formula(i : @hol_model.Nat) -> @hol_model.Nat {
  if i < @hol_model.nat(3) {
    @hol_model.nat(16) + i
  } else if i == @hol_model.nat(3) {
    @hol_model.nat(0)
  } else if i % @hol_model.nat(2) == @hol_model.nat(0) {
    @hol_model.nat(6) + i / @hol_model.nat(2)
  } else {
    @hol_model.nat(9) - i / @hol_model.nat(2)
  }
}

///|
#hol.spec
pub fn append_bits(
  x : @hol_model.Nat,
  n : @hol_model.Nat,
  y : @hol_model.Nat,
  k : @hol_model.Nat,
) -> (@hol_model.Nat, @hol_model.Nat) {
  (x + @hol_model.nat_pow(@hol_model.nat(2), n) * y, n + k)
}

///|
#hol.spec
pub fn flush_byte(
  x : @hol_model.Nat,
  n : @hol_model.Nat,
) -> (Byte, @hol_model.Nat, @hol_model.Nat) {
  (@hol_model.word8(x), x / @hol_model.nat(256), n - @hol_model.nat(8))
}

///|
#hol.spec
pub fn fixed_width(s : @hol_model.Nat) -> @hol_model.Nat {
  if s < @hol_model.nat(144) {
    @hol_model.nat(8)
  } else if s < @hol_model.nat(256) {
    @hol_model.nat(9)
  } else if s < @hol_model.nat(280) {
    @hol_model.nat(7)
  } else {
    @hol_model.nat(8)
  }
}

///|
#hol.spec
pub fn fixed_code(s : @hol_model.Nat) -> @hol_model.Nat {
  if s < @hol_model.nat(144) {
    s + @hol_model.nat(48)
  } else if s < @hol_model.nat(256) {
    s + @hol_model.nat(256)
  } else if s < @hol_model.nat(280) {
    s - @hol_model.nat(256)
  } else {
    s - @hol_model.nat(88)
  }
}

///|
#hol.spec
pub fn field_end(
  fields : @list.List[(@hol_model.Nat, @hol_model.Nat)],
  p : @hol_model.Nat,
) -> @hol_model.Nat {
  match fields {
    Empty => p
    More(f, tail=fs) => field_end(fs, p + f.0)
  }
}

///|
#hol.spec
pub fn pack_fields(
  fields : @list.List[(@hol_model.Nat, @hol_model.Nat)],
) -> (@hol_model.Nat, @hol_model.Nat) {
  match fields {
    Empty => (@hol_model.nat(0), @hol_model.nat(0))
    More(f, tail=fs) =>
      append_bits(f.1, f.0, pack_fields(fs).0, pack_fields(fs).1)
  }
}

///|
#hol.spec
pub fn packet_legal(
  fields : @list.List[(@hol_model.Nat, @hol_model.Nat)],
) -> Bool {
  match fields {
    Empty => true
    More(f, tail=fs) =>
      f.1 < @hol_model.nat_pow(@hol_model.nat(2), f.0) && packet_legal(fs)
  }
}

///|
#hol.spec
pub fn deflate_bound(n : @hol_model.Nat, f : @hol_model.Nat) -> @hol_model.Nat {
  n +
  @hol_model.nat(5) *
  (if n == @hol_model.nat(0) {
    @hol_model.nat(1)
  } else {
    (n + @hol_model.nat(32767)) / @hol_model.nat(32768)
  }) +
  f
}

///|
#hol.spec
pub fn store_extra(n : @hol_model.Nat) -> @hol_model.Nat {
  (n - @hol_model.nat(1)) / @hol_model.nat(32768)
}

///|
#hol.spec
pub fn store_add(
  n : @hol_model.Nat,
  ys : @list.List[Byte],
  r : (@hol_model.Nat, @list.List[Byte]),
) -> (@hol_model.Nat, @list.List[Byte]) {
  (n + r.0, @hol_model.list_append(ys, r.1))
}

///|
#hol.spec
pub fn fast_seed(dict : @list.List[Byte]?) -> @list.List[Byte] {
  match dict {
    None => @list.List([])
    Some(d) => d
  }
}

///|
#hol.spec
pub fn fast_zlib(
  d : @list.List[Byte]?,
  xs : @list.List[Byte],
  w : @list.List[Byte],
) -> @list.List[Byte] {
  @hol_model.list_append(
    store_zhead(d),
    @hol_model.list_append(w, store_be32(adler32(xs))),
  )
}

///|
#hol.spec
pub fn fast_stored_size(
  r : @hol_model.Nat,
  n : @hol_model.Nat,
) -> @hol_model.Nat {
  n +
  @hol_model.nat(5) +
  (if @hol_model.nat(5) < r { @hol_model.nat(1) } else { @hol_model.nat(0) })
}

///|
#hol.spec
pub fn fast_use_fixed(
  r : @hol_model.Nat,
  n : @hol_model.Nat,
  b : @hol_model.Nat,
) -> Bool {
  b < @hol_model.nat(8) * (n + @hol_model.nat(5)) &&
  r + b < @hol_model.nat(8) * fast_stored_size(r, n)
}

///|
#hol.spec
pub fn fast_cost(
  last : Bool,
  r : @hol_model.Nat,
  n : @hol_model.Nat,
  b : @hol_model.Nat,
) -> (@hol_model.Nat, @hol_model.Nat) {
  if fast_use_fixed(r, n, b) {
    if last {
      ((r + b + @hol_model.nat(7)) / @hol_model.nat(8), @hol_model.nat(0))
    } else {
      ((r + b) / @hol_model.nat(8), (r + b) % @hol_model.nat(8))
    }
  } else {
    (fast_stored_size(r, n), @hol_model.nat(0))
  }
}

///|
#hol.spec
pub fn standard_best(
  valid : Bool,
  f : @hol_model.Nat,
  d : @hol_model.Nat,
) -> @hol_model.Nat {
  if valid && d < f {
    d
  } else {
    f
  }
}

///|
#hol.spec
pub fn standard_type(
  valid : Bool,
  r : @hol_model.Nat,
  n : @hol_model.Nat,
  f : @hol_model.Nat,
  d : @hol_model.Nat,
) -> @hol_model.Nat {
  if fast_use_fixed(r, n, standard_best(valid, f, d)) {
    if valid && d < f {
      @hol_model.nat(2)
    } else {
      @hol_model.nat(1)
    }
  } else {
    @hol_model.nat(0)
  }
}

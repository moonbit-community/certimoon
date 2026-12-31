///|
#hol.spec
pub fn stream_flat(chunks : @list.List[@list.List[Byte]]) -> @list.List[Byte] {
  match chunks {
    Empty => @list.List([])
    More(x, tail=cs) => @hol_model.list_append(x, stream_flat(cs))
  }
}

///|
#hol.spec
pub fn stream_enc_inv(
  input : @list.List[Byte],
  wire : @list.List[Byte],
  cs : @list.List[@list.List[Byte]],
  left : @list.List[Byte],
  seen : @list.List[Byte],
  sent : @list.List[Byte],
) -> Bool {
  input == @hol_model.list_append(seen, stream_flat(cs)) &&
  wire == @hol_model.list_append(sent, left)
}

///|
#hol.spec
pub fn stream_done(
  cs : @list.List[@list.List[Byte]],
  left : @list.List[Byte],
  cap : @hol_model.Nat,
) -> Bool {
  cs == @list.List([]) && @hol_model.list_length(left) <= cap
}

///|
#hol.spec
pub fn stream_wait(
  cs : @list.List[@list.List[Byte]],
  left : @list.List[Byte],
  cap : @hol_model.Nat,
  p : @hol_model.Nat,
) -> Bool {
  cs == @list.List([]) || (cap < p && cap <= @hol_model.list_length(left))
}

///|
#hol.spec
pub fn stream_count(
  left : @list.List[Byte],
  cap : @hol_model.Nat,
  b : Bool,
  p : @hol_model.Nat,
) -> @hol_model.Nat {
  if b {
    cap
  } else if p <= @hol_model.list_length(left) {
    p
  } else {
    @hol_model.list_length(left)
  }
}

///|
#hol.spec
pub fn stream_join(
  x : @list.List[Byte],
  y : @list.List[Byte],
  r : (@list.List[Byte], @list.List[Byte], @hol_model.Nat),
) -> (@list.List[Byte], @list.List[Byte], @hol_model.Nat) {
  (
    @hol_model.list_append(x, r.0),
    @hol_model.list_append(y, r.1),
    @hol_model.nat_succ(r.2),
  )
}

///|
#hol.spec
pub fn stream_seed(
  f : @hol_model.Nat,
  d : @list.List[Byte]?,
) -> @list.List[Byte] {
  if f == @hol_model.nat(2) {
    @list.List([])
  } else {
    fast_seed(d)
  }
}

///|
#hol.spec
pub fn stream_overhead(
  f : @hol_model.Nat,
  d : @list.List[Byte]?,
) -> @hol_model.Nat {
  if f == @hol_model.nat(0) {
    @hol_model.nat(0)
  } else if f == @hol_model.nat(1) {
    if d == None {
      @hol_model.nat(6)
    } else {
      @hol_model.nat(10)
    }
  } else {
    @hol_model.nat(18)
  }
}

///|
#hol.spec
pub fn stream_call_bound(
  cs : @list.List[@list.List[Byte]],
  h : @hol_model.Nat,
) -> @hol_model.Nat {
  @hol_model.list_length(cs) +
  deflate_bound(@hol_model.list_length(stream_flat(cs)), h) +
  @hol_model.nat(1)
}

///|
#hol.spec
pub fn ring_len(n : @hol_model.Nat) -> @hol_model.Nat {
  if n < @hol_model.nat(32768) {
    n
  } else {
    @hol_model.nat(32768)
  }
}

///|
#hol.spec
pub fn ring_next(p : @hol_model.Nat) -> @hol_model.Nat {
  if p == @hol_model.nat(32767) {
    @hol_model.nat(0)
  } else {
    @hol_model.nat_succ(p)
  }
}

///|
#hol.spec
pub fn ring_slot(p : @hol_model.Nat, i : @hol_model.Nat) -> @hol_model.Nat {
  if i < p {
    p - @hol_model.nat_succ(i)
  } else {
    p + @hol_model.nat(32768) - @hol_model.nat_succ(i)
  }
}

///|
#hol.spec
pub fn ring_read(
  r : (@hol_model.Nat) -> Byte,
  p : @hol_model.Nat,
  d : @hol_model.Nat,
) -> Byte {
  r(ring_slot(p, d - @hol_model.nat(1)))
}

///|
#hol.spec
pub fn ring_push(
  r : (@hol_model.Nat) -> Byte,
  p : @hol_model.Nat,
  x : Byte,
) -> (@hol_model.Nat) -> Byte {
  (j : @hol_model.Nat) => if j == p { x } else { r(j) }
}

///|
#hol.spec
pub fn ring_start(seed : @list.List[Byte]) -> @hol_model.Nat {
  if @hol_model.list_length(seed) < @hol_model.nat(32768) {
    @hol_model.list_length(seed)
  } else {
    @hol_model.nat(0)
  }
}

///|
#hol.spec
pub fn sync_flat(
  schedule : @list.List[(@list.List[Byte], Bool)],
) -> @list.List[Byte] {
  match schedule {
    Empty => @list.List([])
    More(x, tail=qs) => @hol_model.list_append(x.0, sync_flat(qs))
  }
}

///|
#hol.spec
pub fn sync_flushes(
  schedule : @list.List[(@list.List[Byte], Bool)],
) -> @hol_model.Nat {
  match schedule {
    Empty => @hol_model.nat(0)
    More(x, tail=qs) =>
      if x.1 {
        @hol_model.nat_succ(sync_flushes(qs))
      } else {
        sync_flushes(qs)
      }
  }
}

///|
#hol.spec
pub fn sync_deflate_bound(
  n : @hol_model.Nat,
  flushes : @hol_model.Nat,
  overhead : @hol_model.Nat,
) -> @hol_model.Nat {
  deflate_bound(n, overhead) + @hol_model.nat(12) * flushes
}

///|
#hol.spec(name="streamDecState")
pub(all) enum StreamDecState {
  #hol.rename("DecCont")
  DecCont(
    (@list.List[Byte], @hol_model.Nat) -> DecodeResult,
    @hol_model.Nat,
    @hol_model.Nat,
    @hol_model.Nat,
    @hol_model.Nat,
  )
}

///|
#hol.spec
#warnings("-unused_value")
pub fn dec_resume(
  state : StreamDecState,
) -> (@list.List[Byte], @hol_model.Nat) -> DecodeResult {
  match state {
    DecCont(f, p, v, n, a) => f
  }
}

///|
#hol.spec
#warnings("-unused_value")
pub fn dec_bits(state : StreamDecState) -> @hol_model.Nat {
  match state {
    DecCont(f, p, v, n, a) => p
  }
}

///|
#hol.spec
#warnings("-unused_value")
pub fn dec_hold(state : StreamDecState) -> @hol_model.Nat {
  match state {
    DecCont(f, p, v, n, a) => v
  }
}

///|
#hol.spec
#warnings("-unused_value")
pub fn dec_width(state : StreamDecState) -> @hol_model.Nat {
  match state {
    DecCont(f, p, v, n, a) => n
  }
}

///|
#hol.spec
#warnings("-unused_value")
pub fn dec_credit(state : StreamDecState) -> @hol_model.Nat {
  match state {
    DecCont(f, p, v, n, a) => a
  }
}

///|
#hol.spec
pub fn dec_exact(s : StreamDecState, used : @hol_model.Nat) -> Bool {
  dec_width(s) < @hol_model.nat(8) &&
  dec_hold(s) < @hol_model.nat_pow(@hol_model.nat(2), dec_width(s)) &&
  dec_bits(s) + dec_width(s) == @hol_model.nat(8) * used
}

///|
#hol.spec
pub fn dec_rank(
  s : StreamDecState,
  cs : @list.List[@list.List[Byte]],
) -> @hol_model.Nat {
  @hol_model.list_length(cs) +
  @hol_model.nat(2064) * @hol_model.list_length(stream_flat(cs)) +
  dec_credit(s)
}

///|
#hol.spec(name="fixedToken")
pub(all) enum FixedToken {
  #hol.rename("EmitByte")
  EmitByte(Byte)
  #hol.rename("EmitMatch")
  EmitMatch(@list.List[Byte], @hol_model.Nat)
}

///|
#hol.spec
#warnings("-unused_value")
pub fn token_push(token : FixedToken, h : @list.List[Byte]) -> @list.List[Byte] {
  match token {
    EmitByte(b) => @list.cons(b, h)
    EmitMatch(xs, d) => @hol_model.list_append(@hol_model.list_reverse(xs), h)
  }
}

///|
#hol.spec
pub fn token_replay(
  tokens : @list.List[FixedToken],
  h : @list.List[Byte],
) -> @list.List[Byte] {
  match tokens {
    Empty => h
    More(u, tail=ts) => token_replay(ts, token_push(u, h))
  }
}

///|
#hol.spec(name="phase")
pub(all) enum Phase {
  #hol.rename("Header")
  Header
  #hol.rename("Tokens")
  Tokens(Bool, @list.List[@hol_model.Nat], @list.List[@hol_model.Nat])
}

///|
#hol.spec(name="zState")
pub(all) enum ZState {
  #hol.rename("ZState")
  ZState(@hol_model.Nat, @list.List[Byte], Phase)
}

///|
#hol.spec(name="decodeResult")
pub(all) enum DecodeResult {
  #hol.rename("Ok")
  Ok(@list.List[Byte], @hol_model.Nat)
  #hol.rename("Invalid")
  Invalid
  #hol.rename("OutputFull")
  OutputFull
  #hol.rename("UnsupportedDictionary")
  UnsupportedDictionary
  #hol.rename("Exhausted")
  Exhausted
  #hol.rename("NeedDictionary")
  NeedDictionary(@hol_model.Nat)
  #hol.rename("WrongDictionary")
  WrongDictionary(@hol_model.Nat)
  #hol.rename("ChecksumMismatch")
  ChecksumMismatch
}

///|
#hol.spec(name="stepResult")
pub(all) enum StepResult {
  #hol.rename("Next")
  Next(ZState)
  #hol.rename("Halt")
  Halt(DecodeResult)
}

///|
#hol.spec
#warnings("-unused_value")
pub fn cursor(state : ZState) -> @hol_model.Nat {
  match state {
    ZState(p, hist, ph) => p
  }
}

///|
#hol.spec
#warnings("-unused_value")
pub fn history(state : ZState) -> @list.List[Byte] {
  match state {
    ZState(p, hist, ph) => hist
  }
}

///|
#hol.spec
#warnings("-unused_value")
pub fn zphase(state : ZState) -> Phase {
  match state {
    ZState(p, hist, ph) => ph
  }
}

///|
#hol.spec
pub fn produced(s : ZState) -> @hol_model.Nat {
  @hol_model.list_length(history(s))
}

///|
#hol.spec
pub fn initial_state(p : @hol_model.Nat) -> ZState {
  ZState(p, @list.List([]), Header)
}

///|
#hol.spec
pub let bad_command : (Bool, ZState) = (false, initial_state(@hol_model.nat(0)))

///|
#hol.spec
pub fn within_limit(limit : @hol_model.Nat?, n : @hol_model.Nat) -> Bool {
  match limit {
    None => true
    Some(c) => n <= c
  }
}

///|
#hol.spec
pub fn advances(input : @list.List[Byte], s : ZState, t : ZState) -> Bool {
  cursor(s) < cursor(t) &&
  cursor(t) <= @hol_model.nat(8) * @hol_model.list_length(input) &&
  produced(s) <= produced(t)
}

///|
#hol.spec
pub fn commit_command(
  limit : @hol_model.Nat?,
  input : @list.List[Byte],
  s : ZState,
  last : Bool,
  t : ZState,
) -> StepResult {
  if !advances(input, s, t) {
    Halt(Invalid)
  } else if !within_limit(limit, produced(t)) {
    Halt(OutputFull)
  } else if last {
    Halt(Ok(@hol_model.list_reverse(history(t)), cursor(t)))
  } else {
    Next(t)
  }
}

///|
#hol.spec
pub fn resume_walk(
  result : StepResult,
  run : (ZState) -> DecodeResult,
) -> DecodeResult {
  match result {
    Next(t) => run(t)
    Halt(r) => r
  }
}

///|
#hol.spec
pub fn shift_zstate(k : @hol_model.Nat, s : ZState) -> ZState {
  ZState(k + cursor(s), history(s), zphase(s))
}

///|
#hol.spec
pub fn shift_cmd(k : @hol_model.Nat, cmd : (Bool, ZState)) -> (Bool, ZState) {
  if cursor(cmd.1) == @hol_model.nat(0) {
    bad_command
  } else {
    (cmd.0, shift_zstate(k, cmd.1))
  }
}

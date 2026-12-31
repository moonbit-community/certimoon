///|
#hol.spec
#warnings("-unused_value")
pub fn finish_flate(result : DecodeResult) -> DecodeResult {
  match result {
    Ok(out, p) => Ok(out, (p + @hol_model.nat(7)) / @hol_model.nat(8))
    Invalid => Invalid
    OutputFull => OutputFull
    UnsupportedDictionary => Invalid
    Exhausted => Invalid
    NeedDictionary(id) => Invalid
    WrongDictionary(id) => Invalid
    ChecksumMismatch => Invalid
  }
}

///|
#hol.spec
pub fn gzip_remaining(
  limit : @hol_model.Nat?,
  n : @hol_model.Nat,
) -> @hol_model.Nat? {
  match limit {
    None => None
    Some(cap) => Some(cap - n)
  }
}

///|
#hol.spec
pub fn gzip_prepend(
  result : DecodeResult,
  prefix : @list.List[Byte],
) -> DecodeResult {
  match result {
    Ok(out, k) => Ok(@hol_model.list_append(prefix, out), k)
    Invalid => Invalid
    OutputFull => OutputFull
    Exhausted => Exhausted
    UnsupportedDictionary => UnsupportedDictionary
    NeedDictionary(id) => NeedDictionary(id)
    WrongDictionary(id) => WrongDictionary(id)
    ChecksumMismatch => ChecksumMismatch
  }
}

///|
#hol.spec
pub fn gzip_join(
  result : DecodeResult,
  len : @hol_model.Nat,
  limit : @hol_model.Nat?,
  run : (@hol_model.Nat?, @hol_model.Nat) -> DecodeResult,
) -> DecodeResult {
  match result {
    Ok(out, k) =>
      if k == len {
        Ok(out, k)
      } else {
        gzip_prepend(
          run(gzip_remaining(limit, @hol_model.list_length(out)), k),
          out,
        )
      }
    Invalid => Invalid
    OutputFull => OutputFull
    Exhausted => Exhausted
    UnsupportedDictionary => UnsupportedDictionary
    NeedDictionary(id) => NeedDictionary(id)
    WrongDictionary(id) => WrongDictionary(id)
    ChecksumMismatch => ChecksumMismatch
  }
}

///|
#hol.spec
pub fn dec_lift(
  result : DecodeResult,
  x : @list.List[Byte],
  y : @list.List[Byte],
) -> DecodeResult {
  match result {
    Ok(ys, k) =>
      Ok(@hol_model.list_append(y, ys), @hol_model.list_length(x) + k)
    Invalid => Invalid
    OutputFull => OutputFull
    Exhausted => Exhausted
    UnsupportedDictionary => UnsupportedDictionary
    ChecksumMismatch => ChecksumMismatch
    NeedDictionary(id) => NeedDictionary(id)
    WrongDictionary(id) => WrongDictionary(id)
  }
}

///|
#hol.spec
pub fn shift_result(result : DecodeResult, m : @hol_model.Nat) -> DecodeResult {
  match result {
    Ok(out, k) => Ok(out, m + k)
    Invalid => Invalid
    OutputFull => OutputFull
    UnsupportedDictionary => UnsupportedDictionary
    Exhausted => Exhausted
    ChecksumMismatch => ChecksumMismatch
    NeedDictionary(id) => NeedDictionary(id)
    WrongDictionary(id) => WrongDictionary(id)
  }
}

// The final length bucket (258) takes precedence over code 284.

///|
#hol.spec
pub fn fixed_length_index(n : @hol_model.Nat) -> @hol_model.Nat {
  if n < @hol_model.nat(4) {
    @hol_model.nat(0)
  } else if n < @hol_model.nat(5) {
    @hol_model.nat(1)
  } else if n < @hol_model.nat(6) {
    @hol_model.nat(2)
  } else if n < @hol_model.nat(7) {
    @hol_model.nat(3)
  } else if n < @hol_model.nat(8) {
    @hol_model.nat(4)
  } else if n < @hol_model.nat(9) {
    @hol_model.nat(5)
  } else if n < @hol_model.nat(10) {
    @hol_model.nat(6)
  } else if n < @hol_model.nat(11) {
    @hol_model.nat(7)
  } else if n < @hol_model.nat(13) {
    @hol_model.nat(8)
  } else if n < @hol_model.nat(15) {
    @hol_model.nat(9)
  } else if n < @hol_model.nat(17) {
    @hol_model.nat(10)
  } else if n < @hol_model.nat(19) {
    @hol_model.nat(11)
  } else if n < @hol_model.nat(23) {
    @hol_model.nat(12)
  } else if n < @hol_model.nat(27) {
    @hol_model.nat(13)
  } else if n < @hol_model.nat(31) {
    @hol_model.nat(14)
  } else if n < @hol_model.nat(35) {
    @hol_model.nat(15)
  } else if n < @hol_model.nat(43) {
    @hol_model.nat(16)
  } else if n < @hol_model.nat(51) {
    @hol_model.nat(17)
  } else if n < @hol_model.nat(59) {
    @hol_model.nat(18)
  } else if n < @hol_model.nat(67) {
    @hol_model.nat(19)
  } else if n < @hol_model.nat(83) {
    @hol_model.nat(20)
  } else if n < @hol_model.nat(99) {
    @hol_model.nat(21)
  } else if n < @hol_model.nat(115) {
    @hol_model.nat(22)
  } else if n < @hol_model.nat(131) {
    @hol_model.nat(23)
  } else if n < @hol_model.nat(163) {
    @hol_model.nat(24)
  } else if n < @hol_model.nat(195) {
    @hol_model.nat(25)
  } else if n < @hol_model.nat(227) {
    @hol_model.nat(26)
  } else if n < @hol_model.nat(258) {
    @hol_model.nat(27)
  } else {
    @hol_model.nat(28)
  }
}

///|
#hol.spec
pub fn fixed_distance_index(n : @hol_model.Nat) -> @hol_model.Nat {
  if n < @hol_model.nat(2) {
    @hol_model.nat(0)
  } else if n < @hol_model.nat(3) {
    @hol_model.nat(1)
  } else if n < @hol_model.nat(4) {
    @hol_model.nat(2)
  } else if n < @hol_model.nat(5) {
    @hol_model.nat(3)
  } else if n < @hol_model.nat(7) {
    @hol_model.nat(4)
  } else if n < @hol_model.nat(9) {
    @hol_model.nat(5)
  } else if n < @hol_model.nat(13) {
    @hol_model.nat(6)
  } else if n < @hol_model.nat(17) {
    @hol_model.nat(7)
  } else if n < @hol_model.nat(25) {
    @hol_model.nat(8)
  } else if n < @hol_model.nat(33) {
    @hol_model.nat(9)
  } else if n < @hol_model.nat(49) {
    @hol_model.nat(10)
  } else if n < @hol_model.nat(65) {
    @hol_model.nat(11)
  } else if n < @hol_model.nat(97) {
    @hol_model.nat(12)
  } else if n < @hol_model.nat(129) {
    @hol_model.nat(13)
  } else if n < @hol_model.nat(193) {
    @hol_model.nat(14)
  } else if n < @hol_model.nat(257) {
    @hol_model.nat(15)
  } else if n < @hol_model.nat(385) {
    @hol_model.nat(16)
  } else if n < @hol_model.nat(513) {
    @hol_model.nat(17)
  } else if n < @hol_model.nat(769) {
    @hol_model.nat(18)
  } else if n < @hol_model.nat(1025) {
    @hol_model.nat(19)
  } else if n < @hol_model.nat(1537) {
    @hol_model.nat(20)
  } else if n < @hol_model.nat(2049) {
    @hol_model.nat(21)
  } else if n < @hol_model.nat(3073) {
    @hol_model.nat(22)
  } else if n < @hol_model.nat(4097) {
    @hol_model.nat(23)
  } else if n < @hol_model.nat(6145) {
    @hol_model.nat(24)
  } else if n < @hol_model.nat(8193) {
    @hol_model.nat(25)
  } else if n < @hol_model.nat(12289) {
    @hol_model.nat(26)
  } else if n < @hol_model.nat(16385) {
    @hol_model.nat(27)
  } else if n < @hol_model.nat(24577) {
    @hol_model.nat(28)
  } else {
    @hol_model.nat(29)
  }
}

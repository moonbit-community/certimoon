///|
#hol.spec
pub fn store_le16(n : @hol_model.Nat) -> @list.List[Byte] {
  @list.List([@hol_model.word8(n), @hol_model.word8(n / @hol_model.nat(256))])
}

///|
#hol.spec
pub fn store_header(
  last : @hol_model.Nat,
  n : @hol_model.Nat,
) -> @list.List[Byte] {
  @list.cons(
    @hol_model.word8(last),
    @hol_model.list_append(store_le16(n), store_le16(@hol_model.nat(65535) - n)),
  )
}

///|
#hol.spec
pub fn store_block(
  last : @hol_model.Nat,
  xs : @list.List[Byte],
) -> @list.List[Byte] {
  @hol_model.list_append(store_header(last, @hol_model.list_length(xs)), xs)
}

///|
#hol.spec
pub fn store_be32(n : @hol_model.Nat) -> @list.List[Byte] {
  @list.List([
    @hol_model.word8(n / @hol_model.nat(16777216)),
    @hol_model.word8(n / @hol_model.nat(65536)),
    @hol_model.word8(n / @hol_model.nat(256)),
    @hol_model.word8(n),
  ])
}

///|
#hol.spec
pub fn store_zhead(dict : @list.List[Byte]?) -> @list.List[Byte] {
  match dict {
    None =>
      @list.List([
        @hol_model.word8(@hol_model.nat(120)),
        @hol_model.word8(@hol_model.nat(1)),
      ])
    Some(d) =>
      @list.cons(
        @hol_model.word8(@hol_model.nat(120)),
        @list.cons(@hol_model.word8(@hol_model.nat(32)), store_be32(adler32(d))),
      )
  }
}

///|
#hol.spec
pub let store_ghead : @list.List[Byte] = @list.List([
  @hol_model.word8(@hol_model.nat(31)),
  @hol_model.word8(@hol_model.nat(139)),
  @hol_model.word8(@hol_model.nat(8)),
  @hol_model.word8(@hol_model.nat(0)),
  @hol_model.word8(@hol_model.nat(0)),
  @hol_model.word8(@hol_model.nat(0)),
  @hol_model.word8(@hol_model.nat(0)),
  @hol_model.word8(@hol_model.nat(0)),
  @hol_model.word8(@hol_model.nat(0)),
  @hol_model.word8(@hol_model.nat(255)),
])

///|
#hol.spec
pub fn sync_marker(c : @hol_model.Nat, r : @hol_model.Nat) -> @list.List[Byte] {
  @hol_model.list_append(
    if @hol_model.nat(5) < r {
      @list.List([@hol_model.word8(c), @hol_model.word8(@hol_model.nat(0))])
    } else {
      @list.List([@hol_model.word8(c)])
    },
    @list.List([
      @hol_model.word8(@hol_model.nat(0)),
      @hol_model.word8(@hol_model.nat(0)),
      @hol_model.word8(@hol_model.nat(255)),
      @hol_model.word8(@hol_model.nat(255)),
    ]),
  )
}

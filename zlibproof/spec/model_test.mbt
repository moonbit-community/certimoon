///|
fn numeral(n : @hol_model.Nat) -> @kernel.Term raise {
  @nums.mk_numeral(@num.num_of_big_int(n.to_bigint()))
}

///|
fn adler_cases() -> Array[(UInt32, Bytes)] {
  [
    (1U, b""),
    (1U, b"Wikipedia"),
    (0xffffffffU, b""),
    (0xfff0fff0U, b"\xff\x00\xff"),
  ]
}

///|
test "Adler equations agree with the executable model and a UInt accumulator" {
  @compressspec.load()
  let conv = decoder_conv()
  for (seed, data) in adler_cases() {
    let xs = @list.List(data.to_array())
    let n = @hol_model.u32_val(seed)
    let lo = @model.adler_lo(n)
    let hi = @model.adler_hi(n)
    let mut a = (seed & 65535U) % 65521U
    let mut b = (seed >> 16) % 65521U
    assert_true(lo == @hol_model.u32_val(a) && hi == @hol_model.u32_val(b))
    for x in data {
      a = (a + x.to_uint()) % 65521U
      b = (b + a) % 65521U
    }
    let (l, h) = @model.adler_chunk(xs, lo, hi)
    assert_true(l == @hol_model.u32_val(a) && h == @hol_model.u32_val(b))
    let sum = @model.adler32_seed_update(n, xs)
    assert_true(sum == @hol_model.u32_val((b << 16) + a))
    let input = bytes_term(xs)
    let check = (
      head : @quote.Quote,
      args : Array[@kernel.Term],
      value : @kernel.Term,
    ) => check_ground(conv, apply_q(head, args), value)
    check(q("adler_lo"), [numeral(n)], numeral(lo))
    check(q("adler_hi"), [numeral(n)], numeral(hi))
    check(
      q("adler_chunk"),
      [input, numeral(lo), numeral(hi)],
      @pair.mk_pair((numeral(l), numeral(h))),
    )
    check(q("adler32_seed_update"), [numeral(n), input], numeral(sum))
    if seed == 1U {
      assert_true(@model.adler32(xs) == sum)
      check(q("adler32"), [input], numeral(@model.adler32(xs)))
    }
  }
}

///|
/// The production Adler kernel is only available on the linear-memory backend.
#cfg(target="wasm")
test "executable Adler model agrees with the live zlib.wasm kernel" {
  for (seed, data) in adler_cases() {
    let xs = @list.List(data.to_array())
    let sum = @model.adler32_seed_update(@hol_model.u32_val(seed), xs)
    assert_eq(@live.update(seed, data[:]), @hol_model.word32(sum))
  }
  for seed in [1U, 0U, 0xfffffffeU, 0xffffffffU] {
    for
      data in [
        b"",
        b"Wikipedia",
        b"\x00\xff",
        Bytes::makei(33, i => (i * 31).to_byte()),
      ] {
      let xs = @list.List(data.to_array())
      let expected = @model.adler32_seed_update(@hol_model.u32_val(seed), xs)
      assert_eq(@live.update(seed, data[:]), @hol_model.word32(expected))
    }
  }
}

///|
test "lifted list constructors preserve the wire order of stored and zlib headers" {
  @compressspec.load()
  // The decoder treats word(n) as a value. Reduce n modulo 256 before
  // comparing each output byte with the model's canonical numeral.
  let conv = @equal.thenc(
    decoder_conv(),
    @equal.depth_conv(@equal.changed_conv(@words.word_word_conv)),
  )
  for
    (expr, model, expected) in [
      (
        q("store_header(1, 4660)"),
        @model.store_header(@hol_model.nat(1), @hol_model.nat(4660)),
        b"\x01\x34\x12\xcb\xed",
      ),
      (q("store_zhead(NONE)"), @model.store_zhead(None), b"\x78\x01"),
      (
        q("store_zhead(SOME([word(65)]))"),
        @model.store_zhead(Some(@list.List([b'A']))),
        b"\x78\x20\x00\x42\x00\x42",
      ),
    ] {
    assert_eq(model.to_array(), expected.to_array())
    check_ground(conv, elab_term(expr), bytes_term(model))
  }
}

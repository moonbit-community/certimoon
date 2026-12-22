// The three length calls borrow one header each. The final call borrows
// exactly the written prefix and the expected checksum cell.

///|
fn dispatch_calls(f : FunctionSpec) -> Array[(Int32, Array[String])] raise {
  let inst = "(inst : Inst)"
  let calls = []
  let src_pts = "pts(val((src : Word[32])),(input : \{bs}))"
  for k in 0..<3 {
    let rest =
      stars(
        [
          src_pts,
          "pts(val((dst : Word[32])),(buf : \{bs}))",
          "zmeta((nw : Word[32]),(work : Word[32]),(m0 : Word[32]),(m1 : Word[32]))",
        ],
        frame,
      )
    let fp = region("zborrow\{k}(\{header_args()},\{rest})")
    calls.push(
      (
        role("length").ordinal,
        [
          inst,
          as_word(reg_vars[2 * k]),
          as_word(reg_vars[2 * k + 1]),
          limits,
          fp,
        ],
      ),
    )
  }
  calls.push((role("member").ordinal, [inst] + f.terms()))
  let rest = [
      src_pts,
      "pts(val((dst : Word[32]))+LENGTH(\{produced}),zrest(LENGTH(\{produced}),(buf : \{bs})))",
      cell("work", 0, "word(zpos(\{res})+4)"),
      "zroom((work : Word[32]))",
    ] +
    headers()
  calls.push(
    (
      role("finish").ordinal,
      [
        inst,
        as_word("dst"),
        as_word("work"),
        produced,
        as_word("word(adler_trailer((input : \{bs}),zpos(\{res})))"),
        "LENGTH((buf : \{bs}))",
        post_facts,
        region(stars(rest, frame)),
      ],
    ),
  )
  calls
}

///|
fn sign_rule() -> Unit raise {
  let w = @words.thm
  let nonneg = lemma(
    "zsmall_sign",
    "∀ n : Num, n < 2147483648 → !word_ilt((word(n) : Word[32]),word(0))",
    seq([
      gen(),
      @tactics.disch_tac,
      rw([w("WORD_ILT"), w("IVAL_WORD_0")]),
      have(
        "ival((word((n : Num)) : Word[32])) == int_of_num(val((word(n) : Word[32])))",
        seq([
          @tactics.match_mp_tac(w("IVAL_EQ_VAL")),
          rw([w("DIMINDEX_32")]),
          calc(),
          val_words_tac(),
          @int.asm_arith_tac,
        ]),
      ),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "zmember_sign",
    "∀ res : MemberResult, LENGTH(zout(res)) < 2147483648 → (word_ilt(zmember_ret(res),word(0)) == !(zkind(res) == 0))",
    seq([
      strip(),
      rw([thm("zmember_ret")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      asimp([nonneg]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
}

///|
fn sign_tac() -> @tactics.Tactic raise {
  seq([
    both([thm("wasm_bool_zero"), thm("zfits")]),
    @logic.split_conjs(),
    have("LENGTH(\{produced}) < 2147483648", @int.asm_arith_tac),
    @tactics.mp_tac(at("zmember_sign", [res])),
    arw([]),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
  ])
}

///|
fn finish_pre() -> @tactics.Tactic raise {
  seq([
    sign_tac(),
    have("!(val((nw : Word[32])) < 4096)", @int.asm_arith_tac),
    have(
      "val((dst : Word[32]))+LENGTH(\{produced}) <= 4294967296",
      @int.asm_arith_tac,
    ),
    take_star(),
    arw(
      ["zmeta", "zmember_ret", "zexpected", "zcount", "zdata", "pts_split"].map(
        thm,
      ) +
      star_rules(),
    ),
  ])
}

///|
fn prove_dispatch(
  f : FunctionSpec,
  specs : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let post = seq([sign_tac(), arw([thm("zreturn")])])
  let done = seq([
    sign_tac(),
    have("!(val((nw : Word[32])) < 4096)", @int.asm_arith_tac),
    take_star(),
    arw(
      ["zreturn", "zmeta", "zexpected", "zcount", "zdata", "pts_split"].map(thm) +
      star_rules(),
    ),
  ])
  sym_prove(
    "zlib_dispatch_body",
    f.body(),
    [],
    [post, finish_pre(), done],
    specs~,
    calls=dispatch_calls(f),
    rws=borrow_rules() + star_rules(),
    kind="lemma",
  )
}

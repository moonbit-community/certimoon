// A packet can end at any byte. Recover the two dirty words at that
// address by decoding precisely four bytes each, even when unaligned.

///|
fn dirty_word(n : String) -> String {
  "deserialise_i32(take(4,drop(\{n},\{emit_buf})))"
}

///|
fn packet_addr(n : String, k : Int32) -> String {
  let off = "word_add(word(\{n}),word(65792))"
  let ptr = if k == 0 { off } else { "word_add(\{off},word(4))" }
  "val(word_add(\{word("p")},\{ptr}))"
}

///|
fn tail_rules() -> Unit raise {
  let n = "(n : Num)"
  let here = "drop(\{n},\{emit_buf})"
  let head = "take(4,\{here})"
  let old = dirty_word(n)
  let capacity = "LENGTH(\{emit_buf}) == 32792"
  let _ = lemma(
    "se_dirty_word",
    "∀ n : Num, ∀ buf : \{bs}, n+4 <= LENGTH(buf) → " +
    "\{here} == APPEND(serialise_i32(\{old}),drop(n+4,buf))",
    seq([
      strip,
      have(
        "LENGTH(\{head}) == 4",
        seq([@tactics.match_mp_tac(thm("bulk_slice_length")), arw([])]),
      ),
      @simp.asm_simp_tac(ths([thm("crc_pack_four")])),
      @tactics.mp_tac(at("bulk_join", [here, "4"])),
      rw([thm("enc_drop")]),
      @tactics.disch_then(t => @tactics.accept_tac(@equal.sym(t))),
    ]),
  )
  let adr = "val(\{word("p")})+98592 <= 4294967296"
  let limits = "∀ p : Word[32], ∀ n : Num, n <= 32774 && \{adr} → "
  let range_ = packet_addr(n, 0) + "+4 <= 4294967296"
  let ptr = (index : String) => {
    seq([
      @tactics.mp_tac(at("enc_dest", [word("p"), index])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
      ),
    ])
  }
  let addrs = lemma(
    "se_packet_offset",
    limits +
    "(\{packet_addr(n,0)} == val(\{output_span})+n && " +
    "\{packet_addr(n,1)} == val(\{output_span})+n+4 && \{range_})",
    seq([
      strip,
      ptr("65792"),
      ptr(n + "+65792"),
      ptr(n + "+65792+4"),
      arw([@equal.gsym(@words.thm("WORD_ADD"))]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "se_packet_range",
    limits + range_,
    seq([strip, @tactics.mp_tac(@bool.spec_all(addrs)), arw([]), strip, arw([])]),
  )
  let packet = "(packet : \{bs})"
  for count in [1, 2] {
    let old = (k : Int32) => {
      "pts(\{packet_addr(n,k)},serialise_i32(\{dirty_word(if k==0 {n} else {n+"+4"})}))"
    }
    let end_ = if count == 1 { "n+4" } else { "n+4+4" }
    let tail = "pts(\{packet_addr(n,count-1)}+4,drop(\{end_},buf))"
    let last = if count == 1 { tail } else { "star(\{old(1)},\{tail})" }
    let rhs = "star(pts(val(\{output_span}),\{packet}),star(\{old(0)},\{last}))"
    let take = (k : String) => {
      seq([
        @tactics.mp_tac(at("se_dirty_word", [k, emit_buf])),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            @int.asm_arith_tac,
            @tactics.disch_then(t => {
              let cv = @simp.rewr_conv(t)
              @tactics.conv_tac(
                @equal.land_conv(
                  @equal.rand_conv(
                    @equal.rand_conv(
                      if k == n {
                        cv
                      } else {
                        @equal.rand_conv(cv)
                      },
                    ),
                  ),
                ),
              )
            }),
          ]),
        ),
      ])
    }
    let _ = lemma(
      "se_tail_view_\{count}",
      "∀ p : Word[32], ∀ n : Num, ∀ buf : \{bs}, ∀ packet : \{bs}, " +
      "\{capacity} && LENGTH(packet) == n && n <= 32774 && \{adr} → enc_out(\{output_span},buf,packet) == \{rhs}",
      seq(
        [
          strip,
          apply_fact("se_packet_offset", [word("p"), n]),
          arw([thm("enc_out")]),
          take(n),
        ] +
        (if count == 2 { [take(n + "+4")] } else { [] }) +
        [arw([thm("pts_split"), thm("serialise_i32_length")])],
      ),
    )
  }
}

///|
fn Emission::packet(e : Emission) -> String {
  if e.mode == 0 {
    "store_block(1,\{raw_data})"
  } else {
    active_packet
  }
}

///|
fn Emission::nbytes(e : Emission) -> String {
  if e.mode == 0 {
    "(" + raw_size + "+5)"
  } else {
    e.charge()
  }
}

///|
fn Emission::dirty(e : Emission, k : Int32) -> String {
  dirty_word(e.nbytes() + (if k == 0 { "" } else { "+4" }))
}

///|
fn Emission::packet_bounds(e : Emission) -> @tactics.Tactic raise {
  if e.mode == 0 {
    return @tactics.all_tac
  }
  let rate = if e.mode == 1 { active_ts } else { e.rate() }
  let rule = if e.mode == 1 { "enc_plan_bound" } else { "enc_std_plan_bound" }
  let args = [
    active_hist,
    raw_data,
    "(NIL : " + bs + ")",
    "(carry : Num)",
    "(rembits : Num)",
    "true",
    rate,
    active_packet,
    "(y : Num)",
    "(s : Num)",
  ]
  let facts = @simp.rewrite_rule(
    ths([@lists.thm("LENGTH"), @arith.thm("ADD_CLAUSES")]),
  )(at(rule, args))
  let cap = at("se_pending_bound", [
    "true",
    "(rembits : Num)",
    raw_size,
    e.rate(),
    "0",
  ])
  let use_ = (t : @kernel.Thm, ants : @tactics.Tactic) => {
    seq([
      @tactics.mp_tac(t),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          ants,
          @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
        ]),
      ),
    ])
  }
  seq([use_(facts, arw([])), use_(cap, @int.asm_arith_tac)])
}

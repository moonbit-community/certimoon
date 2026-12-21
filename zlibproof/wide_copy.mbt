// Four stores as one instruction. Histories are newest first, so the
// low byte of an i32 becomes the oldest of the four committed bytes.

///|
fn wide_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let four = arith("4 == SUC(SUC(SUC(SUC(0))))")
  let step4 = arith("∀ n : Num, n+4 == SUC(SUC(SUC(SUC(n))))")
  let vars = "∀ buf : \{bs}, ∀ hist : \{bs}, "
  let vs = "∀ a : Word[8], ∀ b : Word[8], ∀ c : Word[8], ∀ d : Word[8], "
  let rest = "zrest(LENGTH(\{history}),(buf : \{bs}))"
  let _ = lemma(
    "zrest4",
    vars +
    "LENGTH(hist)+4 <= LENGTH(buf) → drop(4,\{rest}) == zrest(LENGTH(hist)+4,buf)",
    seq([
      strip(),
      have("LENGTH(\{history}) <= \{capacity}", @int.asm_arith_tac),
      get_fact(
        "zquad_split",
        [rest, "0"],
        tac=seq([asimp([thm("zrest_length")]), @int.asm_arith_tac]),
      ),
      have("(ys : \{bs}) == NIL", arw([@equal.gsym(l("LENGTH_EQ_NIL"))])),
      rw([step4, thm("zrest")]),
      @tactics.first_x_assum(t => {
        guard @basics.is_eq(@kernel.concl(t)) &&
          @equal.lhs(@kernel.concl(t)) == tm(rest) else {
          return @tactics.no_tac
        }
        @simp.once_rewrite_tac(ths([t]))
      }),
      arw([thm("zquad"), four, l("APPEND"), l("TL"), @wasm.thm("drop")]),
    ]),
  )
  let _ = lemma(
    "zbuffer4",
    vars +
    vs +
    "LENGTH(hist)+4 <= LENGTH(buf) → zput4(zbuffer(buf,hist),LENGTH(hist),deserialise_i32([a,b,c,d])) == zbuffer(buf,CONS(d,CONS(c,CONS(b,CONS(a,hist)))))",
    seq([
      strip(),
      get_fact("zrest4", ["(buf : \{bs})", history]),
      @tactics.mp_tac(at("zslice", ["REVERSE(\{history})", rest, "4"])),
      rw([l("LENGTH_REVERSE")]),
      @tactics.disch_then(t => {
        rw([
          thm("zput4"),
          thm("zbuffer"),
          thm("zfour_roundtrip"),
          t,
          l("LENGTH"),
          l("REVERSE"),
          @equal.gsym(l("APPEND_ASSOC")),
          l("APPEND"),
        ])
      }),
      arw([step4]),
    ]),
  )
  let _ = lemma(
    "zstored4",
    vars +
    "∀ input : \{bs}, ∀ i : Num, ∀ n : Num, LENGTH(hist)+4 <= LENGTH(buf) → zput4(zbuffer(buf,hist),LENGTH(hist),deserialise_i32(zquad(input,i))) == zbuffer(buf,stored_bytes(4,input,i,hist)) && LENGTH(stored_bytes(4,input,i,hist)) == LENGTH(hist)+4 && stored_bytes(n+4,input,i,hist) == stored_bytes(n,input,i+4,stored_bytes(4,input,i,hist))",
    seq([
      strip(),
      asimp([thm("zquad"), thm("zbuffer4")]),
      rw([step4, four, thm("stored_bytes"), l("LENGTH")]),
      rw([a("ADD_CLAUSES"), a("ADD1"), @equal.gsym(a("ADD_ASSOC"))]),
      calc(),
      rw([]),
    ]),
  )
  let _ = lemma(
    "zcopy4",
    "∀ n : Num, ∀ d : Num, ∀ hist : \{bs}, copy(n+4,d,hist) == copy(n,d,copy(4,d,hist))",
    rw([step4, four, thm("copy"), a("ADD_CLAUSES")]),
  )
  let d = "(d : Num)"
  let b = "(buf : \{bs})"
  let out = "LENGTH(\{history})"
  let _ = lemma(
    "zmatch4",
    vars +
    "∀ d : Num, 4 <= d && d <= LENGTH(hist) && LENGTH(hist)+4 <= LENGTH(buf) → zput4(zbuffer(buf,hist),LENGTH(hist),deserialise_i32(zquad(zbuffer(buf,hist),LENGTH(hist)-d))) == zbuffer(buf,copy(4,d,hist))",
    seq(
      [strip(), rw([thm("zquad")])] +
      [0, 1, 2, 3].map(k => {
        let i = if k == 0 { d } else { "\{d}-\{k}" }
        let j = if k == 0 { "\{out}-\{d}" } else { "\{out}-\{d}+\{k}" }
        seq([
          have("\{j} == \{out}-(\{i})", @int.asm_arith_tac),
          get_fact("zbuffer_read", [b, history, i]),
        ])
      }) +
      [
        asimp([thm("zbuffer4")]),
        rw([
          four,
          thm("copy"),
          l("EL_CONS"),
          a("ADD_CLAUSES"),
          arith("∀ d : Num, ∀ n : Num, ∀ m : Num, d-n-m == d-(n+m)"),
        ]),
        calc(),
        have("!(\{d}-1 == 0) && !(d-2 == 0) && !(d-3 == 0)", @int.asm_arith_tac),
        @logic.split_conjs(),
        arw([]),
      ],
    ),
  )
  let _ = lemma(
    "zrle4",
    vars +
    "LENGTH(hist)+4 <= LENGTH(buf) → zput4(zbuffer(buf,hist),LENGTH(hist),word_mul(word_zx(EL(0,hist)),word(16843009))) == zbuffer(buf,copy(4,1,hist))",
    seq([
      strip(),
      asimp([thm("zbroadcast"), thm("zbuffer4")]),
      rw([four, thm("copy"), a("SUB_REFL"), l("EL"), l("HD")]),
    ]),
  )
}

///|
fn wide_loop(
  match_ : Bool,
  rle : Bool,
  body : @kernel.Term,
  labels : Array[String],
) -> Fragment raise {
  let name = if rle { "zrle" } else if match_ { "zmatch" } else { "zstored" }
  let rank = ranked_by("(n : Num)")
  let pre = copy_state(match_, "n < LENGTH(buf)+1")
  let d = "(offset : Num)"
  let i = "(i : Num)"
  let r = "(r : Num)"
  let out = "LENGTH(\{history})"
  let dest = "(buf : \{bs})"
  let more = "\{r}-4"
  let known = seq([
    both([thm("zand_bool")]),
    comparisons(),
    @logic.split_conjs(),
    have(
      "4 <= \{r} && \{out}+4 <= \{capacity} && \{out} <= \{capacity}",
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    asimp([thm("zword_sub"), thm("zbuffer_length")]),
    val_words_tac(),
  ])
  let side = seq([known, @int.asm_arith_tac])
  let step = if match_ {
    let offset = if rle { "1" } else { d }
    seq([
      known,
      if rle {
        seq([
          have("\{d} == 1", @int.asm_arith_tac),
          @logic.subst_only("offset"),
          get_fact("zbuffer_read", [dest, history, "1"]),
          get_fact("zrle4", [dest, history]),
        ])
      } else {
        get_fact("zmatch4", [dest, history, d])
      },
      have("\{r} == (\{more})+4", @int.asm_arith_tac),
      @tactics.pop_assum(t => {
        @tactics.assume_tac(
          @equal.sym(
            @kernel.trans(
              @equal.ap_term(tm("(n : Num) => copy(n,\{offset},\{history})"), t)
              |> @equal.beta_rule,
              at("zcopy4", [more, offset, history]),
            ),
          ),
        )
      }),
      witnesses({
        "hist": "copy(4,\{offset},\{history})",
        "n": more,
        "offset": offset,
      }),
      take_star(),
      asimp([thm("zword_sub")]),
      val_words_tac(),
      arw([
        @arith.thm("SUB_REFL"),
        thm("copy_length"),
        @equal.gsym(@words.thm("WORD_ADD")),
      ]),
      strip(),
      arw([]),
      @int.asm_arith_tac,
    ])
  } else {
    seq([
      known,
      get_fact("zstored4", [dest, history, source, i, more]),
      have("\{i}+4+(\{more}) == i+r && \{more}+4 == r", @int.asm_arith_tac),
      @logic.split_conjs(),
      @tactics.first_x_assum(t => {
        guard @logic.eq_of(@kernel.concl(t), "stored_bytes") else {
          return @tactics.no_tac
        }
        @tactics.assume_tac(@equal.sym(t))
      }),
      witnesses({
        "hist": "stored_bytes(4,\{source},\{i},\{history})",
        "n": more,
        "i": "\{i}+4",
        "p": "8*(\{i}+4)",
      }),
      take_star(),
      val_words_tac(),
      asimp([
        thm("zword_sub"),
        thm("le_bits"),
        @equal.gsym(@words.thm("WORD_ADD")),
      ]),
      strip(),
      arw([]),
      @int.asm_arith_tac,
    ])
  }
  let stop = seq([witnesses({ "n": r }), arw([]), @int.asm_arith_tac])
  let load = if rle {
    "zhistory_load"
  } else if match_ {
    "zwide_dst_load"
  } else {
    "zwide_load"
  }
  cut(
    name + "_wide_step",
    copy_state(match_, "n == r"),
    @basics.dest_list(body).to_array(),
    pre,
    [copy_state(match_, "n < r")] + labels,
    [side, side, step, stop],
    inner=true,
    rules=[load, "zwide_dst_store"],
  ).ranked(name + "_wide", "r", capacity, pre, rank, rank)
}

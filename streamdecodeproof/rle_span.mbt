// A repeat can start its extra field immediately after a symbol. The
// two readers share the unconsumed high bits of the last claimed byte.

///|
fn sd_extra_cursor() -> Unit raise {
  let p = "(p : Num)"
  let c = "(c : \{bs})"
  let input = "(input : \{bs})"
  let u = word("hu")
  let w = word("hw")
  let x = "take(val(\{u}),\{input})"
  let prefix_ = "APPEND(\{c},\{x})"
  let _ = lemma(
    "sd_extra_cursor",
    "∀ c : \{bs}, ∀ input : \{bs}, ∀ x : \{bs}, ∀ len : Word[32], ∀ q : Num, ∀ p : Num, " +
    "∀ hu : Word[32], ∀ hr : Word[32], ∀ hw : Word[32], ∀ need : Word[32], " +
    "sd_read_span(c,input,x,len,q,p,hu,hr,hw) && val(need) <= 16 → sd_fcursor(c,input,p,need,len,hu,hr,hw,word(0),word(0))",
    seq([
      gen,
      rw([thm("sd_read_span")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("length_take", [input, "val(\{u})"], @int.asm_arith_tac),
      sd_fact(
        "dec_prefix_bits",
        ["val(\{w})", prefix_, "drop(val(\{u}),\{input})", p],
        seq([arw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac]),
      ),
      @tactics.rule_assum_tac(
        @simp.pure_rewrite_rule(
          ths([@equal.gsym(@lists.thm("APPEND_ASSOC")), thm("bulk_join")]),
        ),
      ),
      arw([
        thm("sd_fcursor"),
        @words.thm("VAL_WORD_0"),
        @arith.thm("ADD_CLAUSES"),
        thm("le_bits"),
      ]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_extra_span() -> Unit raise {
  let c = "(c : \{bs})"
  let x = "(x : \{bs})"
  let input = "(input : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let u = word("u")
  let g = word("g")
  let need = word("need")
  let len = word("len")
  let regs = ["u", "r", "w", "a", "g"].map(word)
  let first = ["hu", "hr", "hw"].map(word)
  let law = at("sd_extra_cursor", [c, input, x, len, q, p] + first + [need])
  let pre = @basics.dest_imp(@kernel.concl(law)).0
  let f = sd_fields(@kernel.assume_rule(pre))
  let h = sd_unfold("sd_read_span", f[0])
  let start = @bool.undisch(law)
  let read = sd_apply(
    at(
      "sd_field_correct",
      [c, input, p, need, len] + first + [word("word(0)"), word("word(0)")],
    ),
    [start, h[6]],
  )
  let done = sd_recover(
    @simp.pure_once_rewrite_rule(ths([thm("sd_field_out")]))(read),
    t => {
      let body = sd_fields(t)
      let cut = sd_unfold(
        "sd_fcursor",
        @bool.mp(at("sd_fcursor_cut", [c, input, p, need, len] + regs), body[1]),
      )
      let data = sd_unfold("sd_fcursor", body[1])
      let mode = sd_under(
        tm(
          "val(\{g}) == val(\{need}) || (val(g) < val(need) && \{word("w")} == word(0) && \{len} == \{u})",
        ),
        [body[3], data[1]],
        seq([sd_both([@equal.gsym(@words.thm("VAL_EQ"))]), @int.asm_arith_tac]),
      )
      let span = (y : String, old : String) => {
        tm(
          "sd_read_span(\{c},\{input},\{y},\{len},\{old},\{p}+val(\{g}),\{u},\{word("r")},\{word("w")})",
        )
      }
      let used = "val(\{first[0]})"
      let before = "take(\{used},\{input})"
      let size = sd_apply(at("length_take", [input, used]), h, solve=j => {
        sd_arithmetic(sd_numbers(h), j)
      })
      let facts = h + data + [body[2], cut[7], size]
      let observe = (goal : @kernel.Term) => {
        sd_under(
          goal,
          [],
          seq([
            rw([thm("sd_read_span")]),
            j => {
              @tactics.accept_tac(
                sd_fill(j.1, facts, b => {
                  sd_under(
                    b,
                    sd_numbers(facts),
                    seq([rw([size]), @int.asm_arith_tac]),
                  )
                }),
              )(j)
            },
          ]),
        )
      }
      sd_pack_witnesses(
        regs,
        sd_pack([
          body[0],
          observe(span(x, q)),
          observe(span(before, p)),
          cut[6],
          mode,
        ]),
      )
    },
  )
  let result = @bool.gen_all(@bool.disch(pre, done))
  sd_closed("sd_extra_span", @kernel.concl(result), result)
}

///|
fn sd_rle_transport() -> Unit raise {
  let c = sd_rle_prior()
  let s = "(view : \{bs})"
  let q = "(q : Num)"
  let pos = sd_header_begin(7)
  let old = sd_header_tree(s, c)
  let tree = sd_rle_tree()
  let prev = tm(sd_rle_history())
  let given = sd_fields(@kernel.assume_rule(tm(sd_rle_history(prior=true)))).map(t => {
      @kernel.concl(t)
    },
  )
  given[14] = tm("dec_bits((t : StreamDecState)) <= 8*LENGTH(\{c})")
  given[13] = tm("\{pos} <= dec_bits((t : StreamDecState))")
  let pre = @bool.list_mk_conj(@list.List(given))
  let f = sd_fields(@kernel.assume_rule(pre))
  let sizes = sd_fields(
    sd_apply(sd_instance("sd_span_limit", sd_header_span_env(q)), [f[5]]),
  )
  let past = sd_header_past(7, f + sizes, f[5], end_=q)
  let equality = sd_fill(tm("\{tree} == \{old}"), past, g => {
    raise Failure(@logic.show(g))
  })
  let bytes = sd_apply(sd_instance("sd_read_bytes", sd_header_span_env(q)), [
    f[5],
  ])
  let current = sd_recover(bytes, h => {
    let replay = @bool.mp(
      at("sd_runs_replay", [
        "(k : Num)",
        c,
        "(a : \{bs})",
        pos,
        old,
        sd_rle_target(),
        "(a : Num)",
        "(lens : \{sd_ns})",
      ]),
      f[18],
    )
    @equal.subs(
      ths([@equal.sym(sd_fields(h)[2]), @equal.sym(equality)]),
      sd_fields(replay)[2],
    )
  })
  let proof = sd_fill(prev, f + sizes + [current], g => {
    sd_under(
      g,
      sd_numbers(f + sizes),
      seq([
        rw(past),
        @tactics.try_tac(
          @logic.solve(
            @tactics.first(@list.List(f.map(t => @tactics.accept_tac(t)))),
          ),
        ),
        @int.asm_arith_tac,
      ]),
    )
  })
  let answer = @bool.gen_all(@bool.disch(pre, @bool.conj(proof, equality)))
  sd_closed("sd_rle_transport", @kernel.concl(answer), answer)
}

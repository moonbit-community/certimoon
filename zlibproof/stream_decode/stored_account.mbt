// A stored pass consumes exactly the bytes it writes. When LEN reaches
// zero, the temporary phase-4 view identifies the completed command
// before end_block selects the next phase in the local register.

///|
fn sd_stored_account() -> Unit raise {
  let s = sd_state
  let v = "(v : StreamDecState)"
  let t = "(t : StreamDecState)"
  let seed = "(seed : \{bs})"
  let c = "(c : \{bs})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let h = "(h : \{bs})"
  let part = "(part : \{bs})"
  let next = "(next : \{bs})"
  let b = "(b : \{bs})"
  let p = "(p : Num)"
  let q = "dec_bits(\{t})"
  let nil = "(NIL : \{bs})"
  let out = "APPEND(\{h},\{part})"
  let os = "APPEND(\{out},\{b})"
  let cs = "APPEND(\{c},\{b})"
  let end_ = "\{q}+8*LENGTH(\{b})"
  let vars = "∀ state : \{bs}, ∀ v : StreamDecState, ∀ seed : \{bs}, ∀ c : \{bs}, ∀ x : \{bs}, ∀ y : \{bs}, ∀ t : StreamDecState, " +
    "∀ next : \{bs}, ∀ h : \{bs}, ∀ part : \{bs}, ∀ p : Num, ∀ b : \{bs}, "
  let base = "sd_account(state,v,x,y,t,seed,c,\{out}) && sd_output_view(\{s},\{next},\{seed},\{out},\{b},\{b}) && " +
    "sd_boundary(\{t},seed,sd_at(state,44),c,\{out},h,p,Header) && sd_header_prefix(state,c,p,\{q},part) && sd_at(state,12) == 4 && sd_at(state,52) == 0 && " +
    "sd_at(next,16) == sd_at(state,16) && sd_at(next,68) == 0 && sd_at(next,76) == 0 && " +
    "sd_at(next,104) == 0 && sd_at(next,108) == 0 && sd_at(next,80)+LENGTH(b) == sd_at(state,80)"
  let old = [s, v, seed, c, out, x, y, t]
  let checkpoint = "sd_checkpoint(\{t},\{c},\{out},\{b},\{b},\{end_},0)"
  let result = "sd_account(next,v,APPEND(x,b),APPEND(y,b),\{checkpoint},seed,\{cs},\{os})"
  let shadow = "sd_write(\{next},12,word(4))"
  let copy = [s, c, p, q, part]
  let facts = seq([
    gen,
    @tactics.disch_tac,
    @logic.split_conjs(),
    sd_fact("sd_account_reader", old, arw([])),
    @tactics.undisch_tac(tm("dec_exact(\{t},LENGTH(\{c}))")),
    rw([thm("dec_exact")]),
    @tactics.disch_tac,
    @logic.split_conjs(),
    @logic.have(
      "dec_width(\{t}) == 0 && \{q} == 8*LENGTH(\{c})",
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
  ])
  let four = word("word(4)")
  let done = seq([
    sd_fact("sd_write_view", [next, "12", four], @int.asm_arith_tac),
    seq(
      [16, 68, 76, 80, 104, 108].map(k => {
        sd_fact(
          "sd_write_other32",
          [next, "12", four, k.to_string()],
          @int.asm_arith_tac,
        )
      }),
    ),
    @tactics.mp_tac(
      at("sd_stored_commit", copy + [h, seed, "sd_at(\{s},44)", t, shadow, b]),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        seq([
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(
            @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
          ),
          arw([@words.word_reduce_conv(tm("val(\{four})"))]),
          @int.asm_arith_tac,
        ]),
        @tactics.disch_tac,
      ]),
    ),
  ])
  let finished = " && 40960 <= LENGTH(next) && sd_at(next,80) == 0"
  for more in [true, false] {
    let ph = if more {
      " && sd_at(next,12) == 4"
    } else {
      finished +
      " && !(sd_at(state,16) == 1) && sd_at(next,12) == 2 && sd_at(next,64) == 0"
    }
    let hist = if more { h } else { os }
    let rem = if more { "APPEND(\{part},\{b})" } else { nil }
    let pos = if more { p } else { end_ }
    let step = if more {
      seq([
        sd_fact(
          "sd_stored_move",
          copy + [next, b],
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first_assum(u => @tactics.accept_tac(u)),
          ]),
        ),
        sd_fact(
          "sd_stored_partial",
          copy + [h, seed, "sd_at(\{s},44)", t, next, b],
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first_assum(u => @tactics.accept_tac(u)),
          ]),
        ),
      ])
    } else {
      seq([
        done,
        @tactics.pop_assum(t => {
          @tactics.first_assum(u => {
            guard @basics.aconv(@kernel.concl(u), tm("!(sd_at(\{s},16) == 1)")) else {
              return @tactics.no_tac
            }
            @tactics.strip_assume_tac(@simp.rewrite_rule(ths([u]))(t))
          })
        }),
      ])
    }
    let _ = lemma(
      if more {
        "sd_account_stored_part"
      } else {
        "sd_account_stored_block"
      },
      vars + base + ph + " → " + result,
      seq([
        facts,
        step,
        @logic.have(
          "sd_command(\{next},\{seed},\{cs},\{hist},\{rem},\{pos},\{end_},Header)",
          seq([
            rw([thm("sd_command")]),
            @tactics.disj1_tac,
            rw([]),
            if more {
              @tactics.first_assum(u => @tactics.accept_tac(u))
            } else {
              seq([
                arw([
                  thm("sd_header_prefix"),
                  thm("sd_field_prefix"),
                  thm("le_bits"),
                  @lists.thm("LENGTH_APPEND"),
                  @arith.thm("ADD_CLAUSES"),
                ]),
                @int.asm_arith_tac,
              ])
            },
          ]),
        ),
        @tactics.first_assum(u => {
          guard @basics.aconv(@kernel.concl(u), tm("dec_width(\{t}) == 0")) else {
            return @tactics.no_tac
          }
          @tactics.mp_tac(
            @simp.pure_rewrite_rule(ths([u]))(
              at(
                "sd_account_output",
                old + [b, b, end_, next, hist, rem, pos, "Header"],
              ),
            ),
          )
        }),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.try_tac(
                @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
              ),
              @tactics.try_tac(
                @logic.solve(
                  seq([
                    @tactics.undisch_tac(
                      tm("sd_output_view(\{s},\{next},\{seed},\{out},\{b},\{b})"),
                    ),
                    rw([thm("sd_output_view")]),
                    strip,
                    @tactics.first_assum(u => {
                      guard @basics.aconv(
                        @kernel.concl(u),
                        tm("sd_at(\{next},44) == sd_at(\{s},44)"),
                      ) else {
                        return @tactics.no_tac
                      }
                      rw([u])
                    }),
                    @tactics.first_assum(u => @tactics.accept_tac(u)),
                  ]),
                ),
              ),
              arw([@lists.thm("APPEND_ASSOC"), @lists.thm("APPEND_NIL")]),
            ]),
            @tactics.disch_then(u => @tactics.accept_tac(u)),
          ]),
        ),
      ]),
      kind="theorem",
    )
  }
  let _ = lemma(
    "sd_account_stored_done",
    vars +
    base +
    finished +
    " && sd_at(state,16) == 1 → " +
    "dec_update(v,APPEND(x,b),APPEND(y,b),\{checkpoint}) && dec_complete(\{checkpoint})",
    seq([
      facts,
      done,
      @tactics.pop_assum(t => {
        @tactics.first_assum(u => {
          guard @basics.aconv(@kernel.concl(u), tm("sd_at(\{s},16) == 1")) else {
            return @tactics.no_tac
          }
          @tactics.strip_assume_tac(@simp.rewrite_rule(ths([u]))(t))
        })
      }),
      @tactics.conj_tac,
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
      ),
      @tactics.match_mp_tac(at("sd_account_last", old + [b, b, end_, "0"])),
      @logic.have(
        "LENGTH(\{h}) <= 258*\{p}",
        seq([
          @tactics.undisch_tac(
            tm("sd_boundary(\{t},\{seed},sd_at(\{s},44),\{c},\{out},\{h},\{p},Header)"),
          ),
          rw([thm("sd_boundary")]),
          strip,
          arw([]),
        ]),
      ),
      sd_fact(
        "sd_stored_ready",
        copy,
        seq([
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first_assum(u => @tactics.accept_tac(u)),
        ]),
      ),
      @tactics.mp_tac(at("align_byte_bounds", ["\{p}+3"])),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
      ),
      rw([@lists.thm("LENGTH_APPEND")]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
}

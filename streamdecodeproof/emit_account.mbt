// Re-establish the command predicate after output. A pending match
// stays at the old token boundary until the last byte is emitted.

///|
fn sd_emit_account() -> Unit raise {
  let s = sd_state
  let v = "(v : StreamDecState)"
  let t = "(t : StreamDecState)"
  let seed = "(seed : \{bs})"
  let c = "(c : \{bs})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let h = "(h : \{bs})"
  let next = "(next : \{bs})"
  let p = "(p : Num)"
  let q = "dec_bits(\{t})"
  let dd = "(dd : \{sd_ns})"
  let ll = "(ll : \{sd_ns})"
  let nil = "(NIL : \{bs})"
  let vars = "∀ state : \{bs}, ∀ v : StreamDecState, ∀ seed : \{bs}, ∀ c : \{bs}, ∀ x : \{bs}, ∀ y : \{bs}, ∀ t : StreamDecState, " +
    "∀ next : \{bs}, ∀ h : \{bs}, ∀ p : Num, ∀ dd : \{sd_ns}, ∀ ll : \{sd_ns}, "
  let ph = "Tokens(sd_at(\{s},16) == 1,\{ll},\{dd})"
  let reset = "sd_at(next,104) == 0 && sd_at(next,108) == 0 && sd_at(next,68) == 0 && sd_at(next,76) == 0"
  let normal = "sd_alphabets(next,ll,dd) && sd_at(next,16) == sd_at(state,16) && \{reset}"
  let primed = "sd_at(next,12) == 8 && sd_at(next,64) == 0 && sd_at(next,72) == 0"
  for path in ["literal", "match", "match_part"] {
    let literal = path == "literal"
    let more = path == "match_part"
    let part = if literal { nil } else { "(part : \{bs})" }
    let b = if literal {
      "[(word(sd_at(\{s},112)) : Word[8])]"
    } else {
      "(b : \{bs})"
    }
    let out = if literal { h } else { "APPEND(\{h},\{part})" }
    let os = "APPEND(\{out},\{b})"
    let old = [s, v, seed, c, out, x, y, t]
    let parse = [s, c, seed, h] +
      (if literal { [] } else { [part] }) +
      [p, q, dd, ll]
    let hist = if more { h } else { os }
    let rem = if more { "APPEND(\{part},\{b})" } else { nil }
    let pos = if more { p } else { q }
    let mode = if literal {
      "sd_at(state,12) == 8 && sd_at(state,108) == 1"
    } else {
      "sd_at(state,12) == 9 && sd_at(state,84) <= sd_at(state,44) && " +
      "seed_copy(LENGTH(b),sd_at(state,84),REVERSE(\{out}),seed) == REVERSE(\{os}) && " +
      (if more {
        "sd_at(next,12) == 9 && sd_at(next,80)+LENGTH(b) == sd_at(state,80) && sd_at(next,84) == sd_at(state,84)"
      } else {
        "LENGTH(b) == sd_at(state,80)"
      })
    }
    let setup = if more { normal } else { "\{normal} && \{primed}" }
    let taken = if literal { "" } else { "∀ part : \{bs}, ∀ b : \{bs}, " }
    let point = "sd_checkpoint(\{t},\{c},\{out},\{nil},\{b},\{q},dec_width(t))"
    let before = "sd_account(state,v,x,y,t,seed,c,\{out}) && sd_output_view(\{s},\{next},\{seed},\{out},\{nil},\{b}) && " +
      "sd_boundary(\{t},seed,sd_at(state,44),c,\{out},h,p,\{ph}) && sd_token_prefix(state,c,seed,h,\{part},p,\{q},dd,ll) && \{mode} && \{setup}"
    let result = "sd_account(next,v,x,APPEND(y,\{b}),\{point},seed,c,\{os})"
    let init = if more {
      sd_fact(
        "sd_match_move",
        parse + [b, next],
        seq([
          @tactics.rule_assum_tac(
            @simp.rewrite_rule(ths([thm("sd_output_view")])),
          ),
          arw([]),
        ]),
      )
    } else {
      seq([
        @tactics.undisch_tac(tm("dec_exact(\{t},LENGTH(\{c}))")),
        rw([thm("dec_exact")]),
        @tactics.disch_tac,
        @logic.split_conjs(),
        sd_fact(
          "sd_reader_start",
          [next, c, q, "0", ll, "15"],
          seq([arw([]), @int.asm_arith_tac]),
        ),
      ])
    }
    let commit = if literal {
      "sd_literal_commit"
    } else if more {
      "sd_match_partial"
    } else {
      "sd_match_commit"
    }
    let command = "sd_command(\{next},\{seed},\{c},\{hist},\{rem},\{pos},\{q},\{ph})"
    let _ = lemma(
      "sd_account_" + path,
      vars + taken + before + " → " + result,
      seq([
        gen,
        @tactics.disch_tac,
        @logic.split_conjs(),
        sd_fact("sd_account_reader", old, arw([])),
        sd_fact(
          commit,
          parse + (if literal { ["sd_at(\{s},44)", t] } else { [b, t] }),
          seq([arw([]), @int.asm_arith_tac]),
        ),
        init,
        @logic.have(
          command,
          seq([
            rw([thm("sd_command")]),
            @tactics.disj2_tac,
            sd_witness([ll, dd]),
            arw(if more { [] } else { [thm("sd_token_prefix")] }),
          ]),
        ),
        @tactics.mp_tac(
          at("sd_account_output", old + [nil, b, q, next, hist, rem, pos, ph]),
        ),
        rw([
          @lists.thm("APPEND_NIL"),
          @lists.thm("LENGTH"),
          @arith.thm("ADD_CLAUSES"),
          @arith.thm("MULT_CLAUSES"),
        ]),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.try_tac(
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
              ),
              @tactics.try_tac(
                @logic.solve(
                  seq([
                    @tactics.undisch_tac(
                      tm("sd_output_view(\{s},\{next},\{seed},\{out},\{nil},\{b})"),
                    ),
                    rw([thm("sd_output_view")]),
                    strip,
                    arw([]),
                  ]),
                ),
              ),
              rw([@lists.thm("APPEND_ASSOC")]),
            ]),
            @tactics.disch_then(t => @tactics.accept_tac(t)),
          ]),
        ),
      ]),
      kind="theorem",
    )
  }
}

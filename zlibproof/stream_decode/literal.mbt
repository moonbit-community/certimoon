// A pending literal is already decoded. Even with no input remaining,
// its output commits exactly one command on every future suffix.

///|
fn sd_literal_rules() -> Unit raise {
  let s = "(state : \{bs})"
  let c = "(c : \{bs})"
  let seed = "(seed : \{bs})"
  let h = "(h : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let dd = "(dd : \{sd_ns})"
  let ll = "(ll : \{sd_ns})"
  let z = "(z : \{bs})"
  let sym = "sd_at(\{s},112)"
  let vars = "∀ state : \{bs}, ∀ c : \{bs}, ∀ seed : \{bs}, ∀ h : \{bs}, ∀ p : Num, ∀ q : Num, ∀ dd : \{sd_ns}, ∀ ll : \{sd_ns}, "
  let work = "sd_token_prefix(state,c,seed,h,NIL,p,q,dd,ll) && sd_at(state,12) == 8 && sd_at(state,108) == 1"
  let _ = lemma(
    "sd_literal_ready",
    vars +
    work +
    " → p < q && \{sym} < 256 && decode_symbol(c,p,ll,15) == (\{sym},q)",
    seq([
      rw([thm("sd_token_prefix"), thm("sd_distance_prefix")]),
      strip,
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      arw([]),
    ]),
  )
  let phase = "Tokens(sd_at(\{s},16) == 1,\{ll},\{dd})"
  let y = "[(word(\{sym}) : Word[8])]"
  let ys = "APPEND(\{h},\{y})"
  let args = [s, c, seed, h, p, q, dd, ll]
  let win = "(win : Num)"
  let _ = lemma(
    "sd_literal_command",
    vars +
    "∀ win : Num, ∀ z : \{bs}, " +
    work +
    " → " +
    "seed_command(seed,win,APPEND(c,z),ZState(p,REVERSE(h),\{phase})) == (false,ZState(q,REVERSE(\{ys}),\{phase}))",
    seq([
      strip,
      sd_fact("sd_literal_ready", args, arw([])),
      sd_fact(
        "sd_symbol_extension",
        [c, z, p, ll, "15", sym, q],
        seq([arw([]), @int.asm_arith_tac]),
      ),
      @logic.have("!(\{q} == 0) && !(285 < \{sym})", @int.asm_arith_tac),
      @logic.split_conjs(),
      arw(
        [
          "seed_command", "zphase", "cursor", "history", "phase_command", "token_command",
        ].map(thm) +
        [
          @pair.thm("FST"),
          @pair.thm("SND"),
          @lists.thm("REVERSE_APPEND"),
          @lists.thm("REVERSE"),
          @lists.thm("APPEND"),
        ],
      ),
    ]),
    kind="theorem",
  )
  let v = "(v : StreamDecState)"
  let width = "dec_width(\{v})"
  let nil = "(NIL : \{bs})"
  let checkpoint = "sd_checkpoint(\{v},\{c},\{h},\{nil},\{y},\{q},\{width})"
  let before = "sd_boundary(\{v},\{seed},\{win},\{c},\{h},\{h},\{p},\{phase})"
  let _ = lemma(
    "sd_literal_commit",
    vars +
    "∀ win : Num, ∀ v : StreamDecState, " +
    work +
    " && \{before} && dec_exact(v,LENGTH(c)) && dec_bits(v) == q → " +
    "dec_demand(v,NIL,\{y}) && sd_boundary(\{checkpoint},seed,win,c,\{ys},\{ys},q,\{phase})",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_literal_ready", args, arw([])),
      @logic.have(
        "LENGTH(\{h}) <= 258*\{p}",
        seq([
          @tactics.undisch_tac(tm(before)),
          rw([thm("sd_boundary")]),
          strip,
          arw([]),
        ]),
      ),
      @tactics.undisch_tac(tm("dec_exact(\{v},LENGTH(\{c}))")),
      rw([thm("dec_exact"), thm("sd_checkpoint"), @lists.thm("APPEND_NIL")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.mp_tac(
        at("sd_command_commit", [
          seed,
          win,
          c,
          h,
          h,
          p,
          phase,
          v,
          nil,
          y,
          q,
          "le_bits(\{c},\{q},\{width})",
          width,
          "2064*LENGTH(\{c})-LENGTH(\{ys})",
          phase,
          "false",
        ]),
      ),
      rw([@lists.thm("APPEND_NIL")]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(
              @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            ),
            @tactics.first(
              @list.List([
                @logic.solve(
                  seq([
                    gen,
                    @tactics.match_mp_tac(
                      at("sd_literal_command", args + [win, z]),
                    ),
                    arw([]),
                  ]),
                ),
                seq([
                  rw([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH")]),
                  @int.asm_arith_tac,
                ]),
              ]),
            ),
          ]),
          @tactics.disch_then(t => @tactics.accept_tac(t)),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

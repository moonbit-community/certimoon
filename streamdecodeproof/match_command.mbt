// Replaying a pending match must include the bytes already emitted. The
// split works even for overlapping copies and references into the seed.

///|
fn sd_match_rules() -> Unit raise {
  let _ = lemma(
    "sd_copy_split",
    "∀ m : Num, ∀ n : Num, ∀ d : Num, ∀ h : \{bs}, ∀ seed : \{bs}, " +
    "seed_copy(m+n,d,h,seed) == seed_copy(n,d,seed_copy(m,d,h,seed),seed)",
    seq([
      @nums.induct_tac,
      arw([@arith.thm("ADD_CLAUSES"), thm("seed_copy_step")]),
    ]),
  )
  let s = "(state : \{bs})"
  let c = "(c : \{bs})"
  let seed = "(seed : \{bs})"
  let h = "(h : \{bs})"
  let part = "(part : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let dd = "(dd : \{sd_ns})"
  let ll = "(ll : \{sd_ns})"
  let z = "(z : \{bs})"
  let n = "sd_at(\{s},80)"
  let d = "sd_at(\{s},84)"
  let a = "(a : Num)"
  let b = "(b : Num)"
  let i = "(i : Num)"
  let j = "(j : Num)"
  let len = "EL(\{i},len_base)+le_bits(\{c},\{a},EL(i,len_extra))"
  let dist = "EL(\{j},dist_base)+le_bits(\{c},\{b},EL(j,dist_extra))"
  let end_len = "\{a}+EL(\{i},len_extra)"
  let first = "decode_symbol(\{c},\{p},\{ll},15) == (257+\{i},\{a})"
  let second = "decode_symbol(\{c},\{end_len},\{dd},15) == (\{j},\{b})"
  let vars = "∀ state : \{bs}, ∀ c : \{bs}, ∀ seed : \{bs}, ∀ h : \{bs}, ∀ part : \{bs}, ∀ p : Num, ∀ q : Num, ∀ dd : \{sd_ns}, ∀ ll : \{sd_ns}, "
  let prefix = "sd_token_prefix(state,c,seed,h,part,p,q,dd,ll) && sd_at(state,12) == 9"
  let whole = "REVERSE(APPEND(\{h},\{part}))"
  let decoded = "∃ a : Num, ∃ i : Num, ∃ b : Num, ∃ j : Num, " +
    "\{first} && p < a && i < 29 && \{second} && \{end_len} < b && j < 30 && " +
    "q == b+EL(j,dist_extra) && \{d} == \{dist} && 1 <= \{d} && \{d} <= LENGTH(h)+LENGTH(seed) && \{d} <= sd_at(state,44) && " +
    "LENGTH(part)+\{n} == \{len} && \{whole} == seed_copy(LENGTH(part),\{d},REVERSE(h),seed)"
  let _ = lemma(
    "sd_match_ready",
    vars + prefix + " → (" + decoded + ")",
    seq([
      rw([thm("sd_token_prefix"), thm("sd_distance_prefix")]),
      strip,
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      sd_witness([a, i, "(a' : Num)", "(sym' : Num)"]),
      arw([]),
    ]),
  )
  let args = [s, c, seed, h, part, p, q, dd, ll]
  let ph = "Tokens(sd_at(\{s},16) == 1,\{ll},\{dd})"
  let win = "sd_at(\{s},44)"
  let bound = "\{prefix} && \{d} <= \{win} && q <= 8*LENGTH(c)"
  let full = "seed_copy(\{n},\{d},\{whole},\{seed})"
  let cmd = "seed_command(seed,\{win},APPEND(c,z),ZState(p,REVERSE(h),\{ph}))"
  let _ = lemma(
    "sd_match_command",
    vars +
    "∀ z : \{bs}, " +
    bound +
    " → p < q && LENGTH(part)+\{n} <= 258 && " +
    "\{cmd} == (false,ZState(q,\{full},\{ph}))",
    seq([
      strip,
      sd_fact("sd_match_ready", args, arw([])),
      sd_fact("sd_length_value", [i, c, a], arw([])),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      sd_fact(
        "sd_symbol_extension",
        [c, z, p, ll, "15", "257+\{i}", a],
        seq([arw([]), @int.asm_arith_tac]),
      ),
      sd_fact(
        "sd_symbol_extension",
        [c, z, end_len, dd, "15", j, b],
        seq([arw([]), @int.asm_arith_tac]),
      ),
      sd_fact(
        "dec_prefix_bits",
        ["EL(\{i},len_extra)", c, z, a],
        @int.asm_arith_tac,
      ),
      sd_fact(
        "dec_prefix_bits",
        ["EL(\{j},dist_extra)", c, z, b],
        @int.asm_arith_tac,
      ),
      @logic.have(
        "!(257+\{i} < 256) && !(257+i == 256) && !(285 < 257+i) && 257+i-257 == i && !(\{a} == 0) && !(\{b} == 0) && !(30 <= \{j})",
        @int.asm_arith_tac,
      ),
      @logic.have(
        "in_bits(APPEND(\{c},\{z}),\{a},EL(\{i},len_extra)) && in_bits(APPEND(c,z),\{b},EL(\{j},dist_extra))",
        seq([
          rw([thm("in_bits"), @lists.thm("LENGTH_APPEND")]),
          @int.asm_arith_tac,
        ]),
      ),
      @logic.split_conjs(),
      @logic.have(
        "1 <= \{dist} && \{dist} <= LENGTH(\{h})+LENGTH(\{seed}) && \{dist} <= \{win}",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @tactics.mp_tac(
        at("sd_copy_split", ["LENGTH(\{part})", n, d, "REVERSE(\{h})", seed]),
      ),
      arw(
        [
          "seed_command", "zphase", "cursor", "history", "phase_command", "token_command",
          "length_command", "distance_command", "match_command",
        ].map(thm) +
        [@pair.thm("FST"), @pair.thm("SND"), @lists.thm("LENGTH_REVERSE")],
      ),
      strip,
      arw([]),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
    ]),
    kind="theorem",
  )
  let out = "APPEND(\{h},\{part})"
  let y = "(y : \{bs})"
  let os = "APPEND(\{out},\{y})"
  let v = "(v : StreamDecState)"
  let nil = "(NIL : \{bs})"
  let w = "dec_width(\{v})"
  let t = "sd_checkpoint(\{v},\{c},\{out},\{nil},\{y},\{q},\{w})"
  let emit = "seed_copy(LENGTH(\{y}),\{d},\{whole},\{seed}) == REVERSE(\{os})"
  let copy = "seed_copy(\{n}-LENGTH(\{y}),\{d},REVERSE(\{os}),\{seed})"
  let witness = vars + "∀ y : \{bs}, "
  let _ = lemma(
    "sd_match_slice",
    witness +
    "∀ z : \{bs}, \{bound} && LENGTH(y) <= \{n} && \{emit} → " +
    "p < q && LENGTH(part)+\{n} <= 258 && \{cmd} == (false,ZState(q,\{copy},\{ph}))",
    seq([
      strip,
      sd_fact("sd_match_command", args + [z], arw([])),
      @logic.have("LENGTH(\{y})+(\{n}-LENGTH(y)) == \{n}", @int.asm_arith_tac),
      @tactics.mp_tac(
        at("sd_copy_split", [
          "LENGTH(\{y})",
          "\{n}-LENGTH(\{y})",
          d,
          whole,
          seed,
        ]),
      ),
      arw([]),
      strip,
      arw([]),
    ]),
    kind="theorem",
  )
  let entry = "sd_boundary(\{v},\{seed},\{win},\{c},\{out},\{h},\{p},\{ph})"
  let ready = "\{prefix} && \{d} <= \{win} && \{emit} && \{entry} && dec_exact(v,LENGTH(c)) && dec_bits(v) == q"
  let max_ = @logic.have(
    "LENGTH(\{h}) <= 258*\{p}",
    seq([
      @tactics.undisch_tac(tm(entry)),
      rw([thm("sd_boundary")]),
      strip,
      arw([]),
    ]),
  )
  let steps = seq([
    gen,
    @tactics.disch_tac,
    @logic.split_conjs(),
    max_,
    @tactics.undisch_tac(tm("dec_exact(\{v},LENGTH(\{c}))")),
    rw([thm("dec_exact")]),
    @tactics.disch_tac,
    @logic.split_conjs(),
    sd_fact(
      "sd_match_slice",
      args + [y, nil],
      seq([arw([]), @int.asm_arith_tac]),
    ),
  ])
  let _ = lemma(
    "sd_match_partial",
    witness +
    "∀ v : StreamDecState, \{ready} && LENGTH(y) <= \{n} → " +
    "dec_demand(v,NIL,y) && sd_boundary(\{t},seed,\{win},c,\{os},h,p,\{ph})",
    seq([
      steps,
      @tactics.mp_tac(
        at("sd_partial_checkpoint", [
          seed, win, c, out, h, p, ph, v, nil, y, q, w,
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
            @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
            gen,
            sd_fact(
              "sd_match_slice",
              args + [y, z],
              seq([arw([]), @int.asm_arith_tac]),
            ),
            arw([
              @pair.thm("SND"),
              thm("history"),
              thm("cursor"),
              thm("sd_preserves_match"),
            ]),
            strip,
            @int.asm_arith_tac,
          ]),
          @tactics.disch_then(t => @tactics.accept_tac(t)),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "sd_match_commit",
    witness +
    "∀ v : StreamDecState, \{ready} && LENGTH(y) == \{n} → " +
    "dec_demand(v,NIL,y) && sd_boundary(\{t},seed,\{win},c,\{os},\{os},q,\{ph})",
    seq([
      steps,
      @tactics.mp_tac(
        at("sd_command_commit", [
          seed,
          win,
          c,
          out,
          h,
          p,
          ph,
          v,
          nil,
          y,
          q,
          "le_bits(\{c},\{q},\{w})",
          w,
          "2064*LENGTH(\{c})-LENGTH(\{os})",
          ph,
          "false",
        ]),
      ),
      rw([thm("sd_checkpoint"), @lists.thm("APPEND_NIL")]),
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
                    sd_fact(
                      "sd_match_slice",
                      args + [y, z],
                      seq([arw([]), @int.asm_arith_tac]),
                    ),
                    arw([@arith.thm("SUB_REFL"), thm("seed_copy_step")]),
                  ]),
                ),
                seq([rw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac]),
              ]),
            ),
          ]),
          @tactics.disch_then(t => @tactics.accept_tac(t)),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let ps = "APPEND(\{part},\{y})"
  let _ = lemma(
    "sd_match_move",
    witness +
    "∀ next : \{bs}, \{prefix} && \{emit} && sd_alphabets(next,ll,dd) && sd_at(next,12) == 9 && " +
    "sd_at(next,44) == \{win} && sd_at(next,84) == \{d} && sd_at(next,80)+LENGTH(y) == \{n} && sd_at(next,68) == 0 && sd_at(next,76) == 0 && " +
    "sd_at(next,108) == 0 && sd_at(next,104) == 0 → sd_token_prefix(next,c,seed,h,\{ps},p,q,dd,ll)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_match_ready", args, arw([])),
      @logic.have(
        "REVERSE(APPEND(\{h},\{ps})) == seed_copy(LENGTH(\{ps}),\{d},REVERSE(\{h}),\{seed})",
        seq([
          rw([
            @lists.thm("APPEND_ASSOC"),
            @lists.thm("LENGTH_APPEND"),
            thm("sd_copy_split"),
          ]),
          @tactics.undisch_tac(tm(emit)),
          arw([]),
          @tactics.disch_then(t => @tactics.accept_tac(@equal.sym(t))),
        ]),
      ),
      rw([thm("sd_token_prefix"), thm("sd_distance_prefix")]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
      ),
      @tactics.disj2_tac,
      sd_witness(["257+\{i}", a]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
      ),
      @tactics.disj2_tac,
      sd_witness([i]),
      rw([]),
      @tactics.conj_tac,
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
      ),
      @tactics.disj2_tac,
      @tactics.disj2_tac,
      sd_witness([j, b]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
      ),
      @tactics.disj2_tac,
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
      ),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([rw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac]),
          ),
          arw([]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

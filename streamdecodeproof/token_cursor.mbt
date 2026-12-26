// Lower bounds on the final cursor of a successful token. These
// also cover reserved codes, a missing distance alphabet and a match
// whose extra field has width zero.

///|
fn sd_probe_cursor() -> Unit raise {
  let c = "(c : \{bs})"
  let a = "(a : Num)"
  let lens = "(lens : \{sd_ns})"
  let probe = "decode_symbol(\{c},\{a},\{lens},15)"
  let _ = lemma(
    "sd_probe_cursor",
    "∀ c : \{bs}, ∀ a : Num, ∀ lens : \{sd_ns}, SND(\{probe}) == 0 || a < SND(\{probe})",
    seq([
      gen,
      @tactics.mp_tac(
        at("sd_probe_progress", ["15", c, "(NIL : \{bs})", a, lens, "1", "0"]),
      ),
      rw([@equal.gsym(thm("decode_symbol"))]),
      @int.arith_tac,
    ]),
  )
}

///|
fn sd_code_cursor() -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let a = "(a : Num)"
  let q = "(q : Num)"
  let lens = "(lens : \{sd_ns})"
  let probe = "decode_symbol(APPEND(\{c},\{z}),\{a},\{lens},15)"
  let _ = lemma(
    "sd_code_cursor",
    "∀ state : \{bs}, ∀ c : \{bs}, ∀ z : \{bs}, ∀ a : Num, ∀ q : Num, ∀ lens : \{sd_ns}, sd_code_prefix(state,c,a,q,lens,15) → " +
    "SND(\{probe}) == 0 || q < SND(\{probe})",
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.mp_tac(
        at("sd_symbol_progress", [
          s,
          c,
          z,
          a,
          lens,
          "15",
          q,
          "FST(\{probe})",
          "SND(\{probe})",
        ]),
      ),
      arw([@pair.thm("PAIR")]),
      @int.arith_tac,
    ]),
  )
}

///|
fn sd_distance_cursor() -> Unit raise {
  let tok = "(tok : (Num,Num))"
  let cmd = "distance_command(seed,win,input,hist,phase,n,tok)"
  let _ = lemma(
    "sd_distance_cursor",
    "∀ seed : \{bs}, ∀ win : Num, ∀ input : \{bs}, ∀ hist : \{bs}, ∀ phase : Phase, ∀ n : Num, ∀ tok : (Num,Num), " +
    "cursor(SND(\{cmd})) == 0 || (0 < SND(\{tok}) && SND(tok)+EL(FST(tok),dist_extra) <= cursor(SND(\{cmd})))",
    seq([
      gen,
      rw(["distance_command", "match_command"].map(thm)),
      @tactics.repeat_tac(@class.cond_cases_tac),
      rw([
        thm("bad_command"),
        thm("initial_state"),
        @pair.thm("SND"),
        thm("cursor"),
      ]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_length_cursor() -> Unit raise {
  let input = "(input : \{bs})"
  let a = "(a : Num)"
  let i = "(i : Num)"
  let lens = "(lens : \{sd_ns})"
  let end_ = "\{a}+EL(\{i},len_extra)"
  let cmd = "length_command(seed,win,input,a,hist,phase,lens,i)"
  let _ = lemma(
    "sd_length_cursor",
    "∀ seed : \{bs}, ∀ win : Num, ∀ input : \{bs}, ∀ hist : \{bs}, ∀ phase : Phase, ∀ a : Num, ∀ lens : \{sd_ns}, ∀ i : Num, " +
    "cursor(SND(\{cmd})) == 0 || \{end_} < cursor(SND(\{cmd}))",
    seq([
      gen,
      rw([thm("length_command")]),
      @class.cond_cases_tac,
      @tactics.try_tac(
        @logic.solve(
          rw([
            thm("bad_command"),
            thm("initial_state"),
            @pair.thm("SND"),
            thm("cursor"),
          ]),
        ),
      ),
      @tactics.mp_tac(at("sd_probe_cursor", [input, end_, lens])),
      @tactics.mp_tac(
        at("sd_distance_cursor", [
          "(seed : \{bs})",
          "(win : Num)",
          input,
          "(hist : \{bs})",
          "(phase : Phase)",
          "EL(\{i},len_base)+le_bits(\{input},\{a},EL(i,len_extra))",
          "decode_symbol(\{input},\{end_},\{lens},15)",
        ]),
      ),
      @int.arith_tac,
    ]),
  )
}

///|
fn sd_token_cursor() -> Unit raise {
  let tok = "(tok : (Num,Num))"
  let cmd = "token_command(seed,win,input,hist,last,ll,dd,tok)"
  let _ = lemma(
    "sd_token_cursor",
    "∀ seed : \{bs}, ∀ win : Num, ∀ input : \{bs}, ∀ hist : \{bs}, ∀ last : Bool, ∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, ∀ tok : (Num,Num), " +
    "cursor(SND(\{cmd})) == 0 || (0 < SND(tok) && SND(tok) <= cursor(SND(\{cmd})))",
    seq([
      gen,
      rw([thm("token_command")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      rw([
        thm("bad_command"),
        thm("initial_state"),
        @pair.thm("SND"),
        thm("cursor"),
      ]),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.mp_tac(
        at("sd_length_cursor", [
          "(seed : \{bs})",
          "(win : Num)",
          "(input : \{bs})",
          "(hist : \{bs})",
          "Tokens((last : Bool),(ll : \{sd_ns}),(dd : \{sd_ns}))",
          "SND(\{tok})",
          "(dd : \{sd_ns})",
          "FST(\{tok})-257",
        ]),
      ),
      @int.asm_arith_tac,
    ]),
  )
}

///|
/// A saved token may finish at the current cursor only when the byte
/// to emit is known, a match is queued or the distance extra is empty.
fn sd_token_bound() -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let seed = "(seed : \{bs})"
  let h = "(h : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let a = "(a : Num)"
  let b = "(a' : Num)"
  let i = "(i : Num)"
  let j = "(sym' : Num)"
  let dd = "(dd : \{sd_ns})"
  let ll = "(ll : \{sd_ns})"
  let sub = "sd_at(\{s},108)"
  let ph = "sd_at(\{s},12)"
  let last = "sd_at(\{s},16) == 1"
  let phase = "Tokens(\{last},\{ll},\{dd})"
  let hist = "REVERSE(\{h})"
  let input = "APPEND(\{c},\{z})"
  let pos = "cursor(SND(seed_command(\{seed},(win : Num),\{input},ZState(\{p},\{hist},\{phase}))))"
  let len = "EL(\{i},len_base)+le_bits(\{input},\{a},EL(i,len_extra))"
  let d = "\{a}+EL(\{i},len_extra)"
  let tok = "decode_symbol(\{input},\{p},\{ll},15)"
  let dist = "decode_symbol(\{input},\{d},\{dd},15)"
  let prefix_ = "sd_token_prefix(\{s},\{c},\{seed},\{h},NIL,\{p},\{q},\{dd},\{ll})"
  let start = ["seed_command", "zphase", "cursor", "history", "phase_command"].map(
    thm,
  )
  let next = seq([
    sd_fact(
      "sd_symbol_extension",
      [c, z, p, ll, "15", "257+\{i}", a],
      seq([arw([]), @int.asm_arith_tac]),
    ),
    @logic.have(
      "!(257+\{i} < 256) && !(257+i == 256) && !(285 < 257+i) && 257+i-257 == i && !(\{a} == 0)",
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    arw(start + [thm("token_command"), @pair.thm("FST"), @pair.thm("SND")]),
  ])
  let field = @tactics.first_assum(t => {
    guard @logic.head_name(@kernel.concl(t)) == "sd_field_prefix" else {
      return @tactics.no_tac
    }
    @tactics.strip_assume_tac(
      @simp.pure_rewrite_rule(ths([thm("sd_field_prefix")]))(t),
    )
  })
  let symbol = (a_ : String, lens : String) => {
    sd_fact("sd_code_cursor", [s, c, z, a_, q, lens], arw([]))
  }
  let in_len = seq([
    @logic.have(
      "in_bits(\{input},\{a},EL(\{i},len_extra))",
      seq([
        rw([thm("in_bits"), @lists.thm("LENGTH_APPEND")]),
        @int.asm_arith_tac,
      ]),
    ),
    arw([thm("length_command")]),
  ])
  let dist_bound = at("sd_distance_cursor", [
    seed, "(win : Num)", input, hist, phase, len, dist,
  ])
  let proof = [
    seq([
      rw(start),
      symbol(p, ll),
      @tactics.mp_tac(
        at("sd_token_cursor", [
          seed, "(win : Num)", input, hist, last, ll, dd, tok,
        ]),
      ),
      @int.asm_arith_tac,
    ]),
    @int.asm_arith_tac,
    seq([
      next,
      @tactics.mp_tac(
        at("sd_length_cursor", [seed, "(win : Num)", input, hist, phase, a, dd, i]),
      ),
      field,
      @int.asm_arith_tac,
    ]),
    seq([
      next,
      @tactics.first_assum(t => {
        guard @logic.head_name(@kernel.concl(t)) == "sd_code_prefix" else {
          return @tactics.no_tac
        }
        seq(
          sd_unfold("sd_code_prefix", t)[:2]
          .to_owned()
          .map(u => @tactics.assume_tac(u)),
        )
      }),
      in_len,
      symbol(d, dd),
      @tactics.mp_tac(dist_bound),
      @int.asm_arith_tac,
    ]),
    seq([
      next,
      sd_fact(
        "sd_symbol_extension",
        [c, z, d, dd, "15", j, b],
        seq([arw([]), @int.asm_arith_tac]),
      ),
      in_len,
      @tactics.mp_tac(dist_bound),
      arw([@pair.thm("FST"), @pair.thm("SND")]),
      field,
      @int.asm_arith_tac,
    ]),
    @int.asm_arith_tac,
  ]
  sd_all(
    "sd_token_bound",
    "\{prefix_} && \{ph} == 8 && !(\{sub} == 1) → " +
    "\{pos} == 0 || \{q} < \{pos} || (q == \{pos} && \{sub} == 4 && sd_at(state,116) == 0)",
    @tactics.thenl(
      seq([
        gen,
        rw([thm("sd_token_prefix"), thm("sd_distance_prefix")]),
        @tactics.disch_tac,
        @logic.split_conjs(),
      ]),
      @list.List(proof),
    ),
  )
}

///|
fn sd_token_ahead() -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let seed = "(seed : \{bs})"
  let h = "(h : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let dd = "(dd : \{sd_ns})"
  let ll = "(ll : \{sd_ns})"
  let sub = "sd_at(\{s},108)"
  let ph = "sd_at(\{s},12)"
  let phase = "Tokens(sd_at(\{s},16) == 1,\{ll},\{dd})"
  let tok = "sd_token_prefix(\{s},\{c},\{seed},\{h},NIL,\{p},\{q},\{dd},\{ll})"
  let vars = [s, c, seed, h]
  let rest = [p, q, dd, ll]
  let copy = vars + ["(NIL : \{bs})"] + rest
  let bound = sd_instance("sd_token_bound", [("(win : Num)", "sd_at(\{s},44)")])
  let pending = seq([@tactics.mp_tac(bound), arw([]), @int.asm_arith_tac])
  sd_all(
    "sd_token_ahead",
    "\{tok} && q <= 8*LENGTH(c) → sd_read_ahead(\{seed},sd_at(state,44),\{c},\{h},\{p},\{phase},\{q})",
    seq([
      gen,
      rw([thm("sd_read_ahead")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      gen,
      @tactics.first_assum(t => {
        guard @logic.head_name(@kernel.concl(t)) == "sd_token_prefix" else {
          return @tactics.no_tac
        }
        @tactics.strip_assume_tac(@drule.match_mp(thm("sd_token_kind"))(t))
      }),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @logic.have(
              "sd_at(\{s},84) <= sd_at(\{s},44)",
              seq([
                @tactics.undisch_tac(tm(tok)),
                rw([thm("sd_token_prefix"), thm("sd_distance_prefix")]),
                strip,
                @int.asm_arith_tac,
              ]),
            ),
            sd_fact("sd_match_command", copy + [z], arw([])),
            arw([@pair.thm("SND"), thm("cursor")]),
            @int.arith_tac,
          ]),
        ),
      ),
      @class.asm_cases_tac(tm("\{sub} == 1")),
      @tactics.try_tac(
        @logic.solve(
          seq([
            sd_fact("sd_literal_command", vars + rest + ["sd_at(\{s},44)", z], arw([])),
            arw([@pair.thm("SND"), thm("cursor")]),
            @int.arith_tac,
          ]),
        ),
      ),
      pending,
    ]),
  )
  sd_all(
    "sd_token_needs_bit",
    "\{tok} && \{ph} == 8 && !(\{sub} == 1) && (\{sub} == 4 → 0 < sd_at(state,116)) → " +
    "sd_read_ahead(\{seed},sd_at(state,44),\{c},\{h},\{p},\{phase},\{q}+1)",
    seq([
      gen,
      rw([thm("sd_read_ahead")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      gen,
      pending,
    ]),
  )
}

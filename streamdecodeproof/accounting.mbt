// One input byte pays for at most eight length-258 copies. Partial
// output is charged against the prefix already consumed, even when a
// call drains a match without supplying another byte.

///|
fn sd_command_credit() -> Unit raise {
  let c = "(c : \{bs})"
  let i = "(i : Num)"
  let a = "(a : Num)"
  let h = "(h : \{bs})"
  let part = "(part : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let dd = "(dd : \{sd_ns})"
  let s = "(state : \{bs})"
  let seed = "(seed : \{bs})"
  let _ = lemma(
    "sd_length_range",
    "∀ i : Num, i < 29 → 3 <= EL(i,len_base) && EL(i,len_base)+EXP(2,EL(i,len_extra)) <= 259",
    seq([
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw([thm("len_base"), thm("len_extra")]),
      @tactics.conv_tac(
        @equal.repeatc(
          @equal.changed_conv(
            @equal.thenc(
              @simp.rewrite_conv(ths([@lists.thm("EL_CONS")])),
              @calc_num.num_reduce_conv,
            ),
          ),
        ),
      ),
      rw([]),
    ]),
  )
  let _ = lemma(
    "sd_length_value",
    "∀ i : Num, ∀ c : \{bs}, ∀ a : Num, i < 29 → 3 <= EL(i,len_base)+le_bits(c,a,EL(i,len_extra)) && EL(i,len_base)+le_bits(c,a,EL(i,len_extra)) <= 258",
    seq([
      gen,
      @tactics.mp_tac(at("le_bits_bound", ["EL(\{i},len_extra)", c, a])),
      @tactics.mp_tac(at("sd_length_range", [i])),
      @int.arith_tac,
    ]),
    kind="theorem",
  )
  let vars = "∀ state : \{bs}, ∀ c : \{bs}, ∀ seed : \{bs}, ∀ h : \{bs}, ∀ part : \{bs}, ∀ p : Num, ∀ q : Num, "
  let token = "state,c,seed,h,part,p,q,dd"
  let _ = lemma(
    "sd_distance_credit",
    vars +
    "∀ dd : \{sd_ns}, ∀ len : Num, sd_distance_prefix(\{token},len) && len <= 258 → part == NIL || (p < q && LENGTH(part) <= 258)",
    seq([rw([thm("sd_distance_prefix")]), strip, arw([]), @int.asm_arith_tac]),
  )
  let _ = lemma(
    "sd_token_credit",
    vars +
    "∀ dd : \{sd_ns}, ∀ ll : \{sd_ns}, sd_token_prefix(\{token},ll) → part == NIL || (p < q && LENGTH(part) <= 258)",
    seq([
      rw([thm("sd_token_prefix")]),
      strip,
      arw([]),
      sd_fact("sd_length_value", [i, c, a], arw([])),
      @tactics.mp_tac(
        at("sd_distance_credit", [
          s,
          c,
          seed,
          h,
          part,
          "\{a}+EL(\{i},len_extra)",
          q,
          dd,
          "EL(\{i},len_base)+le_bits(\{c},\{a},EL(i,len_extra))",
        ]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([arw([]), seq([strip, arw([]), @int.asm_arith_tac])]),
      ),
    ]),
  )
  let sum = "LENGTH(h)+LENGTH(part) <= 258*q"
  let _ = lemma(
    "sd_header_credit",
    "∀ state : \{bs}, ∀ c : \{bs}, ∀ h : \{bs}, ∀ part : \{bs}, ∀ p : Num, ∀ q : Num, " +
    "sd_header_prefix(state,c,p,q,part) && LENGTH(h) <= 258*p && p <= q → \{sum}",
    seq([
      rw([thm("sd_header_prefix"), thm("sd_stored_prefix")]),
      gen,
      @tactics.repeat_tac(seq([@class.cond_cases_tac, rw([])])),
      strip,
      arw([@lists.thm("LENGTH")]),
      @tactics.mp_tac(at("align_byte_bounds", ["\{p}+3"])),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_command_credit",
    vars +
    "∀ phase : Phase, sd_command(state,seed,c,h,part,p,q,phase) && LENGTH(h) <= 258*p && p <= q → \{sum}",
    seq([
      rw([thm("sd_command")]),
      strip,
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              @tactics.match_mp_tac(
                at("sd_header_credit", [s, c, h, part, p, q]),
              ),
              arw([]),
            ]),
          ),
          seq([
            @tactics.mp_tac(
              at("sd_token_credit", [
                s,
                c,
                seed,
                h,
                part,
                p,
                q,
                dd,
                "(ll : \{sd_ns})",
              ]),
            ),
            arw([]),
            strip,
            arw([@lists.thm("LENGTH")]),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
fn sd_accounting() -> Unit raise {
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let cs = "APPEND(\{c},\{x})"
  let ys = "APPEND(\{out},\{y})"
  let v = "(v : StreamDecState)"
  let q = "(q : Num)"
  let w = "(width : Num)"
  let bytes = "∀ v : StreamDecState, ∀ c : \{bs}, ∀ out : \{bs}, "
  let vars = bytes +
    "∀ x : \{bs}, ∀ y : \{bs}, ∀ q : Num, ∀ width : Num, "
  let ready = "dec_exact(v,LENGTH(c)) && dec_credit(v)+LENGTH(out) == 2064*LENGTH(c)"
  let exact = "q+width == 8*LENGTH(\{cs}) && width < 8"
  let args = [v, c, out, x, y, q, w]
  let next = "sd_checkpoint(\{args.join(",")})"
  let hold = "le_bits(\{cs},\{q},\{w})"
  def(
    "sd_checkpoint",
    "\{next} == dec_next(v,x,y,q,\{hold},width,2064*LENGTH(\{cs})-LENGTH(\{ys}))",
  )
  let _ = lemma(
    "sd_checkpoint_update",
    vars +
    "\{ready} && dec_demand(v,x,y) && \{exact} && LENGTH(\{ys}) <= 258*q → " +
    "dec_update(v,x,y,\{next}) && dec_exact(\{next},LENGTH(\{cs})) && dec_credit(\{next})+LENGTH(\{ys}) == 2064*LENGTH(\{cs})",
    seq([
      gen,
      @tactics.mp_tac(at("le_bits_bound", [w, cs, q])),
      rw(
        [
          "sd_checkpoint", "dec_update", "dec_next", "dec_bits", "dec_width", "dec_hold",
          "dec_credit", "dec_exact",
        ].map(thm) +
        [@lists.thm("LENGTH_APPEND")],
      ),
      strip,
      arw([]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let s = "(state : \{bs})"
  let seed = "(seed : \{bs})"
  let p = "(p : Num)"
  let ph = "(phase : Phase)"
  let h = "(h : \{bs})"
  let part = "(part : \{bs})"
  let inv = "sd_boundary(\{next},\{seed},sd_at(state,44),\{cs},\{ys},\{h},\{p},\{ph})"
  let _ = lemma(
    "sd_checkpoint_residual",
    vars +
    "∀ state : \{bs}, ∀ seed : \{bs}, ∀ h : \{bs}, ∀ part : \{bs}, ∀ p : Num, ∀ phase : Phase, " +
    "\{ready} && dec_demand(v,x,y) && \{exact} && \{inv} && \{ys} == APPEND(h,part) && " +
    "sd_command(state,seed,\{cs},h,part,p,q,phase) && sd_history(state,seed,\{ys}) && " +
    "sd_at(state,40) == MOD(LENGTH(\{ys}),4294967296) && sd_at(state,48) == \{hold} && sd_at(state,52) == width → " +
    "dec_update(v,x,y,\{next}) && sd_residual(state,\{next},seed,\{cs},\{ys})",
    seq([
      gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      @logic.have(
        "dec_bits(\{next}) == \{q} && dec_width(\{next}) == \{w} && dec_hold(\{next}) == \{hold}",
        rw(
          ["sd_checkpoint", "dec_next", "dec_bits", "dec_width", "dec_hold"].map(
            thm,
          ),
        ),
      ),
      @logic.split_conjs(),
      @logic.have(
        "\{p} <= \{q} && LENGTH(\{h}) <= 258*p",
        seq([
          @tactics.undisch_tac(tm(inv)),
          arw([thm("sd_boundary")]),
          strip,
          arw([]),
        ]),
      ),
      @logic.split_conjs(),
      sd_fact("sd_command_credit", [s, cs, seed, h, part, p, q, ph], arw([])),
      sd_fact(
        "sd_checkpoint_update",
        args,
        seq([arw([]), arw([@lists.thm("LENGTH_APPEND")])]),
      ),
      @tactics.undisch_tac(tm("\{ys} == APPEND(\{h},\{part})")),
      arw([thm("sd_residual")]),
      @tactics.disch_tac,
      sd_witness([p, h, part, ph]),
      arw([]),
    ]),
    kind="theorem",
  )
}

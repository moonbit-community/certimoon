// The stored command covers the header, complement and entire payload.
// At a suspension, all accepted payload bytes end exactly at the end of
// the historical input. Future input starts at the next payload byte.

///|
fn sd_stored_rules() -> Unit raise {
  let l = @lists.thm
  let s = "(state : \{bs})"
  let c = "(c : \{bs})"
  let h = "(h : \{bs})"
  let seed = "(seed : \{bs})"
  let part = "(part : \{bs})"
  let z = "(z : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let r = "align_byte(\{p}+3)"
  let start = "DIV(\{r},8)+4"
  let count = "le_bits(\{c},\{r},16)"
  let n = "sd_at(\{s},80)"
  let vars = "∀ state : \{bs}, ∀ c : \{bs}, ∀ p : Num, ∀ q : Num, ∀ part : \{bs}, "
  let ready = "sd_header_prefix(state,c,p,q,part) && sd_at(state,12) == 4 && q == 8*LENGTH(c)"
  let _ = lemma(
    "sd_drop_append",
    "∀ c : \{bs}, ∀ i : Num, ∀ z : \{bs}, i <= LENGTH(c) → drop(i,APPEND(c,z)) == APPEND(drop(i,c),z)",
    seq([
      @lists.list_induct_tac,
      @nums.induct_tac,
      arw([
        l("LENGTH"),
        l("APPEND"),
        @wasm.thm("drop"),
        @arith.thm("LE_SUC"),
        arith("∀ k : Num, !(SUC(k) <= 0)"),
      ]),
    ]),
  )
  let _ = lemma(
    "sd_stored_ready",
    vars +
    ready +
    " → p+3 <= q && sd_at(state,16) == stream_bit(c,p) && le_bits(c,p+1,2) == 0 && " +
    "\{count}+le_bits(c,\{r}+16,16) == 65535 && \{count} == LENGTH(part)+\{n} && " +
    "q == \{r}+32+8*LENGTH(part) && \{start}+LENGTH(part) == LENGTH(c) && drop(\{start},c) == part",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.undisch_tac(tm("sd_header_prefix(\{s},\{c},\{p},\{q},\{part})")),
      arw([
        thm("sd_header_prefix"),
        thm("sd_stored_prefix"),
        arith("!(4 == 2)"),
        arith("!(4 == 3)"),
        arith("!(4 == 5)"),
        arith("!(4 == 6)"),
        arith("!(4 == 7)"),
        thm("sd_dynamic_prefix"),
      ]),
      strip,
      @logic.have(
        "\{start}+LENGTH(\{part}) == LENGTH(\{c})",
        seq([
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("align_byte")]))),
          rw([thm("align_byte"), thm("store_div8")]),
          @int.asm_arith_tac,
        ]),
      ),
      @logic.have(
        "LENGTH(drop(\{start},\{c})) == LENGTH(\{part})",
        seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      @tactics.mp_tac(
        at("store_slice", ["drop(\{start},\{c})", "(NIL : \{bs})"]),
      ),
      rw([l("APPEND_NIL")]),
      arw([]),
      strip,
      arw([]),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.undisch_tac(
        tm("\{part} == take(LENGTH(\{part}),drop(\{start},\{c}))"),
      ),
      arw([]),
      @tactics.disch_then(t => @tactics.accept_tac(@equal.sym(t))),
    ]),
  )
  let _ = lemma(
    "sd_take_append",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ k : Num, take(LENGTH(xs)+k,APPEND(xs,ys)) == APPEND(xs,take(k,ys))",
    seq([
      @lists.list_induct_tac,
      arw([
        l("LENGTH"),
        l("APPEND"),
        @arith.thm("ADD_CLAUSES"),
        @wasm.thm("take"),
      ]),
    ]),
  )
  let args = [s, c, p, q, part]
  let win = "(win : Num)"
  let env = vars + "∀ h : \{bs}, ∀ seed : \{bs}, ∀ win : Num, ∀ z : \{bs}, "
  let cmd = "seed_command(\{seed},\{win},APPEND(\{c},\{z}),ZState(\{p},REVERSE(\{h}),Header))"
  let size = "LENGTH(\{part})+\{n}"
  let buf = "APPEND(\{c},\{z})"
  let out = "APPEND(\{h},\{part})"
  let bytes = "APPEND(\{out},take(\{n},\{z}))"
  let after = "(sd_at(\{s},16) == 1,ZState(\{q}+8*\{n},REVERSE(\{bytes}),Header))"
  let _ = lemma(
    "sd_stored_command",
    env +
    ready +
    " → \{cmd} == (if \{n} <= LENGTH(z) { \{after} } else { bad_command })",
    seq([
      strip,
      sd_fact("sd_stored_ready", args, arw([])),
      sd_fact("dec_prefix_bit", [c, z, p], @int.asm_arith_tac),
      sd_fact("dec_prefix_bits", ["2", c, z, "\{p}+1"], @int.asm_arith_tac),
      sd_fact("dec_prefix_bits", ["16", c, z, r], @int.asm_arith_tac),
      sd_fact("dec_prefix_bits", ["16", c, z, "\{r}+16"], @int.asm_arith_tac),
      @logic.have(
        "\{size}+le_bits(\{c},\{r}+16,16) == 65535",
        @int.asm_arith_tac,
      ),
      @logic.have(
        "in_bits(\{buf},\{p},3) && in_bits(\{buf},\{r},32) && (in_bits(\{buf},\{r},32+8*(\{size})) == (\{n} <= LENGTH(\{z})))",
        seq([rw([thm("in_bits"), l("LENGTH_APPEND")]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      @class.asm_cases_tac(tm("\{n} <= LENGTH(\{z})")),
      arw(
        [
          "seed_command", "zphase", "cursor", "history", "phase_command", "block_command",
          "stored_command",
        ].map(thm),
      ),
      sd_fact("sd_drop_append", [c, start, z], @int.asm_arith_tac),
      @tactics.mp_tac(
        at("store_bytes_slice", [size, buf, start, "REVERSE(\{h})"]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([rw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
          @tactics.disch_then(t => {
            @tactics.mp_tac(
              @equal.ap_term(
                tm("(REVERSE : (\{bs}) -> \{bs})"),
                @bool.conjunct1(t),
              ),
            )
          }),
        ]),
      ),
      arw([l("REVERSE_REVERSE"), thm("sd_take_append"), l("APPEND_ASSOC")]),
      @logic.have(
        "\{r}+32+8*(\{size}) == 8*LENGTH(\{c})+8*\{n}",
        @int.asm_arith_tac,
      ),
      @logic.have(
        "\{r}+32+8*(\{size}) == \{r}+32+8*LENGTH(\{part})+8*\{n}",
        @int.arith_tac,
      ),
      strip,
      arw([]),
    ]),
    kind="theorem",
  )
  let y = "(y : \{bs})"
  let next = "(next : \{bs})"
  let cs = "APPEND(\{c},\{y})"
  let ps = "APPEND(\{part},\{y})"
  let os = "APPEND(\{out},\{y})"
  let end_ = "\{q}+8*LENGTH(\{y})"
  let moved = "sd_header_prefix(\{next},\{cs},\{p},\{end_},\{ps})"
  let relation = "sd_at(next,12) == 4 && sd_at(next,16) == sd_at(state,16) && sd_at(next,68) == 0 && sd_at(next,76) == 0 && " +
    "sd_at(next,104) == 0 && sd_at(next,108) == 0 && sd_at(next,80)+LENGTH(y) == \{n}"
  let _ = lemma(
    "sd_stored_move",
    vars +
    "∀ next : \{bs}, ∀ y : \{bs}, \{ready} && \{relation} → \{moved} && \{end_} == 8*LENGTH(\{cs})",
    seq([
      strip,
      sd_fact("sd_stored_ready", args, arw([])),
      sd_fact("dec_prefix_bit", [c, y, p], @int.asm_arith_tac),
      sd_fact("dec_prefix_bits", ["2", c, y, "\{p}+1"], @int.asm_arith_tac),
      sd_fact("dec_prefix_bits", ["16", c, y, r], @int.asm_arith_tac),
      sd_fact("dec_prefix_bits", ["16", c, y, "\{r}+16"], @int.asm_arith_tac),
      sd_fact("sd_drop_append", [c, start, y], @int.asm_arith_tac),
      @tactics.mp_tac(at("store_slice", [ps, "(NIL : \{bs})"])),
      rw([l("APPEND_NIL"), l("LENGTH_APPEND")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([
        thm("sd_header_prefix"),
        thm("sd_stored_prefix"),
        arith("!(4 == 2)"),
        arith("!(4 == 3)"),
        l("LENGTH_APPEND"),
      ]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let v = "(v : StreamDecState)"
  let nil = "(NIL : \{bs})"
  let start_boundary = "sd_boundary(\{v},\{seed},\{win},\{c},\{out},\{h},\{p},Header)"
  let context = vars +
    "∀ h : \{bs}, ∀ seed : \{bs}, ∀ win : Num, ∀ v : StreamDecState, "
  let _ = lemma(
    "sd_stored_eof",
    context + "\{ready} && 0 < \{n} && \{start_boundary} → dec_reject(v,NIL)",
    seq([
      strip,
      @tactics.match_mp_tac(
        at("sd_boundary_eof", [seed, win, c, out, h, p, "Header", v]),
      ),
      arw([]),
      gen,
      @tactics.match_mp_tac(
        at("sd_walk_bad", [seed, win, c, out, h, p, "Header", nil, "(cap : Num)"]),
      ),
      sd_fact("sd_stored_command", args + [h, seed, win, nil], arw([])),
      @logic.have("!(\{n} <= 0)", @int.asm_arith_tac),
      arw([l("LENGTH")]),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "sd_preserves_append",
    "∀ h : \{bs}, ∀ y : \{bs}, sd_preserves(REVERSE(h),REVERSE(APPEND(h,y)))",
    seq([
      rw([
        thm("sd_preserves"),
        l("REVERSE_REVERSE"),
        l("LENGTH_REVERSE"),
        l("LENGTH_APPEND"),
        l("EL_APPEND"),
      ]),
      strip,
      arw([]),
      @int.arith_tac,
    ]),
  )
  let t = "sd_checkpoint(\{v},\{c},\{out},\{y},\{y},\{end_},0)"
  let flow = context +
    "∀ next : \{bs}, ∀ y : \{bs}, \{ready} && \{relation} && \{start_boundary}"
  let advanced = [next, cs, p, end_, ps]
  let _ = lemma(
    "sd_stored_partial",
    flow +
    " → dec_demand(v,y,y) && sd_boundary(\{t},seed,win,\{cs},\{os},h,p,Header)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_stored_move", args + [next, y], arw([])),
      @tactics.match_mp_tac(
        at("sd_partial_checkpoint", [
          seed, win, c, out, h, p, "Header", v, y, y, end_, "0",
        ]),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
      ),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([sd_fact("sd_stored_ready", args, arw([])), @int.asm_arith_tac]),
          ),
          seq([
            gen,
            sd_fact(
              "sd_stored_command",
              advanced + [h, seed, win, z],
              seq([
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.first_assum(u => @tactics.accept_tac(u)),
              ]),
            ),
            @class.asm_cases_tac(tm("sd_at(\{next},80) <= LENGTH(\{z})")),
            arw([
              l("APPEND_ASSOC"),
              @pair.thm("SND"),
              thm("cursor"),
              thm("history"),
              thm("bad_command"),
              thm("initial_state"),
              thm("sd_preserves_append"),
            ]),
            rw([thm("advances"), thm("cursor")]),
            strip,
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let last = "(sd_at(\{s},16) == 1)"
  let _ = lemma(
    "sd_stored_commit",
    flow +
    " && sd_at(next,80) == 0 → dec_demand(v,y,y) && " +
    "(if \{last} { dec_complete(\{t}) } else { sd_boundary(\{t},seed,win,\{cs},\{os},\{os},\{end_},Header) })",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_stored_move", args + [next, y], arw([])),
      sd_fact("sd_stored_ready", args, arw([])),
      @logic.have(
        "LENGTH(\{h}) <= 258*\{p}",
        seq([
          @tactics.undisch_tac(tm(start_boundary)),
          rw([thm("sd_boundary")]),
          strip,
          arw([]),
        ]),
      ),
      @tactics.mp_tac(at("align_byte_bounds", ["\{p}+3"])),
      @tactics.disch_tac,
      @logic.split_conjs(),
      rw([thm("sd_checkpoint")]),
      @tactics.match_mp_tac(
        at("sd_command_commit", [
          seed,
          win,
          c,
          out,
          h,
          p,
          "Header",
          v,
          y,
          y,
          end_,
          "le_bits(\{cs},\{end_},0)",
          "0",
          "2064*LENGTH(\{cs})-LENGTH(\{os})",
          "Header",
          last,
        ]),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
      ),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              gen,
              @tactics.mp_tac(
                at("sd_stored_command", advanced + [h, seed, win, z]),
              ),
              @tactics.thenl(
                @tactics.ants_tac,
                @list.List([
                  seq([
                    @tactics.repeat_tac(@tactics.conj_tac),
                    @tactics.first_assum(u => @tactics.accept_tac(u)),
                  ]),
                  arw([
                    l("APPEND_ASSOC"),
                    @arith.thm("LE_0"),
                    @wasm.thm("take"),
                    l("APPEND_NIL"),
                    @arith.thm("ADD_CLAUSES"),
                    @arith.thm("MULT_CLAUSES"),
                  ]),
                ]),
              ),
            ]),
          ),
          seq([rw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

// Returning a symbol always advances beyond the saved prefix, even when
// no new byte was fetched. A successful probe is stable under extension.

///|
fn sd_search_progress() -> Unit raise {
  let input = "(input : \{bs})"
  let z = "(z : \{bs})"
  let p = "(p : Num)"
  let d = "(d : Num)"
  let a = "(a : Num)"
  let lens = "(lens : \{sd_ns})"
  let huff = "huff_search(k,input,p,lens,d,a)"
  let bit = "stream_bit(\{input},\{p})"
  let _ = lemma(
    "sd_probe_progress",
    "∀ k : Num, ∀ input : \{bs}, ∀ z : \{bs}, ∀ p : Num, ∀ lens : \{sd_ns}, ∀ d : Num, ∀ a : Num, " +
    "!(SND(\{huff}) == 0) → p < SND(\{huff}) && SND(\{huff}) <= 8*LENGTH(input) && " +
    "huff_search(k,APPEND(input,z),p,lens,d,a) == \{huff}",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("huff_search"), @pair.thm("SND")]),
        seq([
          gen,
          @class.asm_cases_tac(tm("in_bits(\{input},\{p},1)")),
          arw([thm("huff_search"), @pair.thm("SND")]),
          @logic.have(
            "\{p} < 8*LENGTH(\{input}) && in_bits(APPEND(\{input},\{z}),\{p},1)",
            seq([
              @tactics.undisch_tac(tm("in_bits(\{input},\{p},1)")),
              rw([thm("in_bits"), @lists.thm("LENGTH_APPEND")]),
              @int.arith_tac,
            ]),
          ),
          @logic.split_conjs(),
          @simp.asm_simp_tac(ths([thm("dec_prefix_bit")])),
          @class.cond_cases_tac,
          arw([@pair.thm("SND")]),
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          @tactics.disch_then(nz => {
            @tactics.first_assum(t => {
              let args = @list.List(
                [input, z, "\{p}+1", lens, "\{d}+1", "2*\{a}+\{bit}"].map(tm),
              )
              let (lt, rest) = @bool.conj_pair(
                @bool.mp(@bool.ispecl(args, t), nz),
              )
              @tactics.thenl(
                @tactics.conj_tac,
                @list.List([
                  seq([@tactics.mp_tac(lt), @int.arith_tac]),
                  @tactics.accept_tac(rest),
                ]),
              )
            })
          }),
        ]),
      ]),
    ),
  )
  let code = "decode_symbol(input,p,lens,k)"
  let _ = lemma(
    "sd_symbol_extension",
    "∀ input : \{bs}, ∀ z : \{bs}, ∀ p : Num, ∀ lens : \{sd_ns}, ∀ k : Num, ∀ sym : Num, ∀ q : Num, " +
    "\{code} == (sym,q) && 0 < q → p < q && q <= 8*LENGTH(input) && decode_symbol(APPEND(input,z),p,lens,k) == (sym,q)",
    seq([
      rw([thm("decode_symbol")]),
      strip,
      @tactics.mp_tac(
        at("sd_probe_progress", ["(k : Num)", input, z, p, lens, "1", "0"]),
      ),
      arw([@pair.thm("SND")]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, seq([strip, arw([])])]),
      ),
    ]),
    kind="theorem",
  )
  let s = "(state : \{bs})"
  let q = "(q : Num)"
  let k = "(k : Num)"
  let g = "sd_at(\{s},76)"
  let _ = lemma(
    "sd_symbol_progress",
    "∀ state : \{bs}, ∀ input : \{bs}, ∀ z : \{bs}, ∀ p : Num, ∀ lens : \{sd_ns}, ∀ k : Num, ∀ q : Num, ∀ sym : Num, ∀ b : Num, " +
    "sd_code_prefix(state,input,p,q,lens,k) && decode_symbol(APPEND(input,z),p,lens,k) == (sym,b) && 0 < b → q < b",
    seq([
      strip,
      @tactics.mp_tac(at("sd_code_extension", [s, input, p, q, lens, k, z])),
      arw([]),
      @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t))),
      @tactics.mp_tac(
        at("sd_probe_progress", [
          "\{k}-\{g}",
          "APPEND(\{input},\{z})",
          z,
          q,
          lens,
          "\{g}+1",
          "sd_at(\{s},72)",
        ]),
      ),
      arw([@pair.thm("SND")]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, seq([strip, arw([])])]),
      ),
    ]),
    kind="theorem",
  )
}

///|
/// The first and last cursors refer to the same input base. The final
/// reservoir can also be discarded on a stored block's byte alignment.
fn sd_parse_rank_rules() -> Unit raise {
  let vars = "∀ base : Num, ∀ n : Num, ∀ cap : Num, ∀ made : Num, ∀ u : Num, ∀ v : Num, ∀ held : Num, ∀ width : Num, ∀ ph : Num, ∀ sub : Num, ∀ next : Num, ∀ mode : Num, "
  let old = "sd_work(n,cap,u,made,held,ph,sub)"
  let after = "sd_work(n,cap,v,made,width,next,mode)"
  let room = "held < 8 && v <= n && made <= cap"
  let skip = "10 <= next || (ph == 8 && ((sub == 2 && next == 8 && mode == 3) || (sub == 4 && next == 9)))"
  let _ = lemma(
    "sd_parse_decreases",
    vars +
    "∀ q : Num, ∀ b : Num, " +
    room +
    " && q+held == 8*(base+u) && b+width <= 8*(base+v) && " +
    "q <= b && (q < b || (ph < 10 && (\{skip}))) → \{after} < \{old}",
    seq([
      gen,
      @tactics.mp_tac(
        at("sd_priority_zero", [
          "(ph : Num)", "(sub : Num)", "(next : Num)", "(mode : Num)",
        ]),
      ),
      @tactics.disch_tac,
      @tactics.disch_tac,
      @tactics.match_mp_tac(thm("sd_step_rank_decreases")),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let s = "(state : \{bs})"
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let q = "(q : Num)"
  let p = "(p : Num)"
  let k = "(k : Num)"
  let args = "∀ state : \{bs}, ∀ c : \{bs}, ∀ p : Num, ∀ q : Num, ∀ k : Num, "
  let before = "\{room} && q+held == 8*(base+u)"
  let _ = lemma(
    "sd_field_decreases",
    vars +
    args +
    "\{before} && sd_field_prefix(state,c,p,q,k) && p+k+width <= 8*(base+v) && " +
    "(k == 0 → ph < 10 && (\{skip})) → \{after} < \{old}",
    seq([
      rw([thm("sd_field_prefix")]),
      gen,
      @tactics.disch_tac,
      @tactics.match_mp_tac(thm("sd_parse_decreases")),
      sd_witness(["(base : Num)", q, "\{p}+\{k}"]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "sd_symbol_decreases",
    vars +
    args +
    "∀ z : \{bs}, ∀ lens : \{sd_ns}, ∀ sym : Num, ∀ b : Num, " +
    "\{before} && sd_code_prefix(state,c,p,q,lens,k) && decode_symbol(APPEND(c,z),p,lens,k) == (sym,b) && " +
    "0 < b && b+width <= 8*(base+v) → \{after} < \{old}",
    seq([
      strip,
      sd_fact(
        "sd_symbol_progress",
        [s, c, z, p, "(lens : \{sd_ns})", k, q, "(sym : Num)", "(b : Num)"],
        arw([]),
      ),
      @tactics.match_mp_tac(thm("sd_parse_decreases")),
      sd_witness(["(base : Num)", q, "(b : Num)"]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
}

// A definitive answer at a command boundary persists for all suffixes.
// Only a search that starves keeps a code and depth in the state header.

///|
fn sd_search_observations() -> Unit raise {
  let xs = "(xs : \{sd_ns})"
  let p = "(p : Num)"
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let d = "(d : Num)"
  let limit = "(limit : Num)"
  let all = "∀ c : \{bs}, ∀ z : \{bs}, ∀ p : Num, ∀ xs : \{sd_ns}, ∀ limit : Num, "
  let valid = "1 <= limit && (tree_complete(xs,limit) || tree_singleton(xs) || ALL((x : Num) => x == 0,xs))"
  let bound = "sd_search_limit(\{xs},\{limit})"
  let rest = "\{limit}-\{bound}"
  let _ = lemma(
    "sd_search_invalid",
    all +
    "\{valid} && p+\{bound} <= 8*LENGTH(c) && dec_misses(\{bound},c,p,xs) → decode_symbol(APPEND(c,z),p,xs,limit) == (0,0)",
    seq([
      gen,
      @tactics.disch_tac,
      sd_fact("sd_no_skipped_codes", [xs, limit], @meson.asm_meson_tac(ths([]))),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      strip,
      sd_fact("sd_limit_bound", [xs, limit], arw([])),
      @logic.have("\{bound}+(\{rest}) == \{limit}", @int.asm_arith_tac),
      @tactics.mp_tac(at("dec_huffman_resume", [bound, c, z, p, xs, rest])),
      arw([]),
      @tactics.disch_tac,
      @tactics.mp_tac(
        at("sd_empty_rows", [
          rest,
          "APPEND(\{c},\{z})",
          "\{p}+\{bound}",
          xs,
          "\{bound}+1",
          "fixed_prefix(\{bound},\{c},\{p})",
          bound,
        ]),
      ),
      arw([arith("∀ x : Num, x < x+1")]),
    ]),
    kind="theorem",
  )
  let fp = "fixed_prefix(SUC(d),c,p)"
  let prior = "p+SUC(d) <= 8*LENGTH(c) && SUC(d) <= limit && dec_misses(d,c,p,xs)"
  let hit = "first(xs,SUC(d)) <= \{fp} && \{fp} < first(xs,SUC(d))+count(xs,SUC(d))"
  let sym = "symbol_at(xs,SUC(d),\{fp}-first(xs,SUC(d)),0)"
  let _ = lemma(
    "sd_search_success",
    all +
    "∀ d : Num, \{prior} && \{hit} → decode_symbol(APPEND(c,z),p,xs,limit) == (\{sym},p+SUC(d))",
    seq([
      strip,
      @logic.have(
        "\{d}+SUC(\{limit}-SUC(\{d})) == \{limit} && \{p}+\{d} <= 8*LENGTH(\{c})",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @tactics.mp_tac(
        at("dec_huffman_resume", [d, c, z, p, xs, "SUC(\{limit}-SUC(\{d}))"]),
      ),
      arw([]),
      @tactics.disch_tac,
      sd_fact("dec_prefix_bits", [d, c, z, p], arw([])),
      sd_fact("dec_prefix_bits", ["SUC(\{d})", c, z, p], arw([])),
      @tactics.mp_tac(
        at("fixed_probe", [d, "APPEND(\{c},\{z})", p, xs, "\{limit}-SUC(\{d})"]),
      ),
      @logic.have(
        "in_bits(APPEND(\{c},\{z}),\{p},SUC(\{d}))",
        seq([
          rw([thm("in_bits"), @lists.thm("LENGTH_APPEND")]),
          @int.asm_arith_tac,
        ]),
      ),
      arw([]),
    ]),
    kind="theorem",
  )
}

///|
fn sd_symbol_result() -> Unit raise {
  let l = @lists.thm
  let _ = lemma(
    "sd_symbol_bound",
    "∀ xs : \{sd_ns}, ∀ d : Num, ∀ j : Num, ∀ i : Num, 0 < d && j < count(xs,d) → symbol_at(xs,d,j,i) < i+LENGTH(xs)",
    seq([
      @lists.list_induct_tac,
      gen,
      rw([
        thm("count"),
        l("FILTER"),
        l("LENGTH"),
        arith("∀ j : Num, !(j < 0)"),
      ]),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @logic.have("!((d : Num) == 0)", @int.asm_arith_tac),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(ths([thm("symbol_at"), thm("count")])),
      ),
      rw([thm("symbol_at"), thm("count")]),
      @class.asm_cases_tac(tm("(h : Num) == (d : Num)")),
      @class.asm_cases_tac(tm("(j : Num) == 0")),
      @tactics.try_tac(@logic.solve(seq([arw([]), @int.asm_arith_tac]))),
      @tactics.first_x_assum(t => {
        @tactics.mp_tac(
          @bool.ispecl(
            @list.List(
              [
                "(d : Num)", "(if (h : Num) == d { (j : Num)-1 } else { j })", "(i : Num)+1",
              ].map(tm),
            ),
            t,
          ),
        )
      }),
      @tactics.repeat_tac(
        @tactics.first_x_assum(t => {
          if @logic.head_name(@kernel.concl(t)) == "<" {
            @tactics.mp_tac(t)
          } else {
            @tactics.no_tac
          }
        }),
      ),
      arw([l("LENGTH")]),
      @int.asm_arith_tac,
    ]),
  )
  let c = "(c : \{bs})"
  let input = "(input : \{bs})"
  let s = "APPEND(\{c},\{input})"
  let p = "(p : Num)"
  let xs = "(lens : \{sd_ns})"
  let d = "(d : Num)"
  let limit = "(limit : Num)"
  let len = word("len")
  let g = word("g")
  let a = word("a")
  let regs = ["u", "r", "w", "a", "g"].map(word)
  let val = "val(\{g})"
  let alphabet = "sd_alphabet(\{xs},\{limit})"
  let full = "APPEND(\{s},z)"
  let pref = "fixed_prefix(d,c,p)"
  let target = "symbol_at(lens,d,\{pref}-first(lens,d),0)"
  let _ = lemma(
    "sd_search_hit",
    "∀ d : Num, ∀ c : \{bs}, ∀ p : Num, ∀ lens : \{sd_ns}, ∀ limit : Num, " +
    "0 < d && p+d <= 8*LENGTH(c) && d <= limit && dec_misses(d-1,c,p,lens) && " +
    "first(lens,d) <= \{pref} && \{pref} < first(lens,d)+count(lens,d) → " +
    "\{target} < LENGTH(lens) && (∀ z : \{bs}, decode_symbol(APPEND(c,z),p,lens,limit) == (\{target},p+d))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([arith("!(0 < 0)")]),
        seq([
          rw([@arith.thm("SUC_SUB1")]),
          strip,
          @tactics.first(
            @list.List([
              seq([
                @tactics.mp_tac(
                  at("sd_symbol_bound", [
                    xs,
                    "SUC(\{d})",
                    "fixed_prefix(SUC(\{d}),\{c},\{p})-first(\{xs},SUC(\{d}))",
                    "0",
                  ]),
                ),
                @int.asm_arith_tac,
              ]),
              seq([@tactics.match_mp_tac(thm("sd_search_success")), arw([])]),
            ]),
          ),
        ]),
      ]),
    ),
  )
  def(
    "sd_alphabet",
    "\{alphabet} == (1 <= limit && (tree_complete(lens,limit) || tree_singleton(lens) || ALL((x : Num) => x == 0,lens)))",
  )
  let out = "(out : \{sd_search_ty})"
  let bound = "sd_search_limit(\{xs},\{limit})"
  def(
    "sd_symbol_out",
    "sd_symbol_out(\{xs},\{limit},\{c},\{input},\{p},\{len},\{out}) == " +
    "(∃ u : Word[32], ∃ r : Word[32], ∃ w : Word[32], ∃ a : Word[32], ∃ g : Word[32], " +
    "\{sd_hcursor} && val(w) < 8 && val(g) <= sd_search_limit(lens,limit) && " +
    "((out == (u,r,w,a,g,\{sd_hbad}) && (∀ z : \{bs}, decode_symbol(\{full},p,lens,limit) == (0,0))) || " +
    "(out == (u,r,w,a,g,\{sd_hshort}) && w == word(0) && len == u && val(g) < sd_search_limit(lens,limit) && dec_misses(val(g),\{s},p,lens)) || " +
    "(∃ sym : Num, out == (u,r,w,a,g,word(sym)) && sym < LENGTH(lens) && 0 < val(g) && " +
    "(∀ z : \{bs}, decode_symbol(\{full},p,lens,limit) == (sym,p+val(g))))))",
  )
  let _ = lemma(
    "sd_cursor_room",
    sd_hvars +
    "\{sd_hcursor} → p+val(g) <= 8*LENGTH(APPEND(c,input)) && val(a) == fixed_prefix(val(g),APPEND(c,input),p)",
    seq([
      rw([thm("sd_hcursor"), l("LENGTH_APPEND")]),
      strip,
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_hout_sound",
    "∀ lens : \{sd_ns}, ∀ limit : Num, ∀ c : \{bs}, ∀ input : \{bs}, ∀ p : Num, ∀ len : Word[32], ∀ out : \{sd_search_ty}, " +
    "\{alphabet} && sd_hout(lens,limit,c,input,p,len,out) → sd_symbol_out(lens,limit,c,input,p,len,out)",
    seq([
      rw([thm("sd_hout"), thm("sd_symbol_out")]),
      @tactics.thenl(
        strip,
        @list.List(
          [0, 1, 2].map(k => {
            seq([
              sd_witness(regs),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.try_tac(
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
              ),
              sd_fact("sd_cursor_room", [c, input, p, len] + regs, arw([])),
              match k {
                0 =>
                  seq([
                    @tactics.disj1_tac,
                    arw([]),
                    gen,
                    @tactics.match_mp_tac(thm("sd_search_invalid")),
                    @tactics.undisch_tac(tm(alphabet)),
                    rw([thm("sd_alphabet")]),
                    @tactics.undisch_tac(
                      tm("dec_misses(\{val},\{s},\{p},\{xs})"),
                    ),
                    @tactics.undisch_tac(tm("\{p}+\{val} <= 8*LENGTH(\{s})")),
                    arw([]),
                    @meson.meson_tac(ths([])),
                  ])
                1 => seq([@tactics.disj2_tac, @tactics.disj1_tac, arw([])])
                _ =>
                  seq([
                    @tactics.disj2_tac,
                    @tactics.disj2_tac,
                    @tactics.exists_tac(
                      tm(
                        "symbol_at(\{xs},\{val},val(\{a})-first(\{xs},\{val}),0)",
                      ),
                    ),
                    @logic.have(
                      "\{bound} <= \{limit}",
                      seq([
                        @tactics.match_mp_tac(thm("sd_limit_bound")),
                        @tactics.undisch_tac(tm(alphabet)),
                        rw([thm("sd_alphabet")]),
                        @meson.meson_tac(ths([])),
                      ]),
                    ),
                    @tactics.mp_tac(at("sd_search_hit", [val, s, p, xs, limit])),
                    @tactics.thenl(
                      @tactics.ants_tac,
                      @list.List([
                        seq([
                          @tactics.first_assum(t => {
                            guard @basics.is_eq(@kernel.concl(t)) &&
                              @kernel.concl(t) ==
                              tm("val(\{a}) == fixed_prefix(\{val},\{s},\{p})") else {
                              return @tactics.no_tac
                            }
                            @tactics.subst1_tac(@equal.gsym(t))
                          }),
                          arw([]),
                          @int.asm_arith_tac,
                        ]),
                        seq([arw([]), @meson.meson_tac(ths([]))]),
                      ]),
                    ),
                  ])
              },
            ])
          }),
        ),
      ),
    ]),
  )
  let _ = lemma(
    "sd_symbol_correct",
    sd_search_vars +
    "\{alphabet} && " +
    sd_search_pre.replace_all(old=" && val(g)+k == 15", new="") +
    " → " +
    sd_search_result
    .replace_all(old="sd_search(k,", new="sd_search(15-val(g),")
    .replace_all(old="sd_hout(", new="sd_symbol_out("),
    seq([
      strip,
      @tactics.match_mp_tac(thm("sd_hout_sound")),
      arw([]),
      @tactics.match_mp_tac(thm("sd_search_correct")),
      arw([]),
    ]),
    kind="theorem",
  )
}

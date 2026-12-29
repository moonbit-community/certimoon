// A Huffman code grows at its low end. The input reservoir is read
// least significant bit first, exactly as for an ordinary field.

///|
let sd_hvars : String = "∀ c : \{bs}, ∀ input : \{bs}, ∀ p : Num, ∀ len : Word[32], " +
  "∀ u : Word[32], ∀ r : Word[32], ∀ w : Word[32], ∀ a : Word[32], ∀ g : Word[32], "

///|
let sd_hcursor = "sd_hcursor(c,input,p,len,u,r,w,a,g)"

///|
fn sd_huffman_bits() -> Unit raise {
  let ar = @arith.thm
  let c = "(c : \{bs})"
  let input = "(input : \{bs})"
  let s = "APPEND(\{c},\{input})"
  let p = "(p : Num)"
  let d = "(d : Num)"
  let r = word("r")
  let a = word("a")
  let g = word("g")
  let u = word("u")
  let w = word("w")
  let len = word("len")
  let plus = arith("∀ d : Num, d+1 == SUC(d)")
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let wc = @tactics.conv_tac(@words.word_reduce_conv)
  let _ = lemma(
    "sd_prefix_bound",
    "∀ d : Num, ∀ input : \{bs}, ∀ p : Num, fixed_prefix(d,input,p) < EXP(2,d)",
    seq([
      @nums.induct_tac,
      gen,
      rw([thm("fixed_prefix"), ar("EXP"), arith("0 < 1")]),
      @tactics.first_assum(t => {
        @tactics.mp_tac(@bool.ispecl(@list.List([input, p].map(tm)), t))
      }),
      @tactics.mp_tac(at("stream_bit_bound", [input, "\{p}+\{d}"])),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_low_bit",
    "∀ input : \{bs}, ∀ p : Num, ∀ r : Word[32], ∀ w : Word[32], " +
    "val(r) == le_bits(input,p,val(w)) && 1 <= val(w) → " +
    "val(word_and(r,word(1))) == stream_bit(input,p) && val(word_jushr(r,word(1))) == le_bits(input,p+1,val(w)-1)",
    seq([
      strip,
      @tactics.mp_tac(at("sd_le_cut", [input, p, "val(\{w})", "1"])),
      @tactics.mp_tac(at("val_low_mask", [r, "1"])),
      @tactics.mp_tac(at("val_jushr", [r, word("word(1)")])),
      wc,
      calc,
      arw([]),
      rw([
        arith("1 == SUC(0)"),
        thm("le_bits"),
        ar("ADD_CLAUSES"),
        ar("MULT_CLAUSES"),
      ]),
      @int.arith_tac,
    ]),
  )
  let low = "word_and(\{r},word(1))"
  let shift = "word_jshl(\{a},word(1))"
  let _ = lemma(
    "sd_prefix_add",
    "∀ input : \{bs}, ∀ p : Num, ∀ d : Num, ∀ a : Word[32], ∀ r : Word[32], " +
    "d < 15 && val(a) == fixed_prefix(d,input,p) && val(word_and(r,word(1))) == stream_bit(input,p+d) → " +
    "val(word_add(\{low},\{shift})) == fixed_prefix(d+1,input,p)",
    seq([
      strip,
      @logic.have(
        "EXP(2,\{d}) <= EXP(2,15)",
        seq([rw([ar("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      calc,
      @tactics.assume_tac(at("sd_prefix_bound", [d, input, p])),
      @tactics.assume_tac(at("stream_bit_bound", [input, "\{p}+\{d}"])),
      @tactics.disch_tac,
      @logic.have(
        "val(\{shift}) == 2*val(\{a})",
        seq([
          @tactics.mp_tac(at("val_jshl", [a, word("word(1)")])),
          wc,
          calc,
          rw([]),
          @tactics.disch_tac,
          arw([]),
          @tactics.match_mp_tac(ar("MOD_LT")),
          @int.asm_arith_tac,
        ]),
      ),
      sd_fact("val_add_nowrap", [low, shift], @int.asm_arith_tac),
      arw([plus, thm("fixed_prefix"), ar("ADD_SYM")]),
    ]),
  )
  def(
    "sd_hcursor",
    "sd_hcursor(\{c},\{input},\{p},\{len},\{u},\{r},\{w},\{a},\{g}) == " +
    "(val(g) <= 15 && val(w) <= 8 && val(u) <= val(len) && val(len) == LENGTH(input) && " +
    "p+val(g)+val(w) == 8*(LENGTH(c)+val(u)) && val(a) == fixed_prefix(val(g),APPEND(c,input),p) && val(r) == le_bits(APPEND(c,input),p+val(g),val(w)))",
  )
  let _ = lemma(
    "sd_hrefill",
    sd_hvars +
    "\{sd_hcursor} && w == word(0) && !(len == u) → " +
    "sd_hcursor(c,input,p,len,word_add(u,word(1)),word_zx(EL(val(u),input)),word(8),a,g)",
    seq([
      rw([thm("sd_hcursor")]),
      strip,
      @logic.subst_only("w"),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(ths([@words.thm("VAL_WORD_0"), ar("ADD_CLAUSES")])),
      ),
      @logic.have(
        "val(\{u}) < val(\{len})",
        seq([
          @tactics.undisch_tac(tm("!(\{len} == \{u})")),
          rw([@equal.gsym(@words.thm("VAL_EQ"))]),
          @int.asm_arith_tac,
        ]),
      ),
      sd_fact("val_add_one", [u, len], arw([])),
      arw([thm("val_byte_zx")]),
      wc,
      arw([
        thm("store_read8"),
        thm("zbyte"),
        @lists.thm("EL_APPEND"),
        arith("∀ a : Num, ∀ b : Num, !(a+b < a) && a+b-a == b"),
      ]),
      @int.asm_arith_tac,
    ]),
  )
  let next = sd_hbit(u, r, w, a, g)
  let _ = lemma(
    "sd_hconsume",
    sd_hvars +
    "\{sd_hcursor} && val(g) < 15 && !(w == word(0)) → " +
    "sd_hcursor(c,input,p,len,\{next.join(",")}) && val(\{next[2]}) < 8 && val(\{next[4]}) == val(g)+1",
    seq([
      rw([
        thm("sd_hcursor"),
        @equal.gsym(@words.thm("VAL_EQ")),
        @words.thm("VAL_WORD_0"),
      ]),
      strip,
      sd_fact(
        "sd_low_bit",
        [s, "\{p}+val(\{g})", r, w],
        seq([arw([]), @int.asm_arith_tac]),
      ),
      sd_fact("sd_prefix_add", [s, p, "val(\{g})", a, r], arw([])),
      sd_fact(
        "val_sub_nowrap",
        [w, word("word(1)")],
        seq([wc, @int.asm_arith_tac]),
      ),
      sd_fact(
        "val_add_nowrap",
        [g, word("word(1)")],
        seq([wc, @int.asm_arith_tac]),
      ),
      arw([@words.thm("VAL_WORD_1"), ar("ADD_ASSOC")]),
      @int.asm_arith_tac,
    ]),
  )
}

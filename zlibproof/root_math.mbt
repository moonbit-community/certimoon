// Compile every root index by running the canonical search on its low
// bits. zpath is a simulation for *all* streams sharing those bits.
// No assumption about the frequency of a code or tree completeness.

///|
fn root_math() -> Unit raise {
  let arg = "∀ xs : \{ns}, ∀ w : Num, ∀ k : Num, "
  let vars = arg + "∀ d : Num, ∀ c : Num, "
  let digit = "word_and(word_jushr((word(k) : Word[32]),word(d)),word(1))"
  let bit = "zroot_bit(k,d)"
  let y = "2*c+\{bit}"
  def("zroot_bit", "zroot_bit(k,d) == val(\{digit})")
  let _ = lemma(
    "zroot_digit",
    "∀ k : Num, ∀ d : Num, \{digit} == word(\{bit}) && \{bit} < 2",
    seq([
      rw([thm("zroot_bit"), @words.thm("WORD_VAL")]),
      rw([thm("zmask_1"), @arith.thm("MOD_LT_EQ"), arith("!(2 == 0)")]),
    ]),
  )
  let _ = lemma(
    "zroot_stream",
    "∀ input : \{bs}, ∀ p : Num, ∀ w : Num, ∀ d : Num, d < w && w <= 15 → zroot_bit(le_bits(input,p,w),d) == stream_bit(input,p+d)",
    seq([
      strip(),
      get_fact("zconsume", [source, "(p : Num)", "(w : Num)", "(d : Num)"]),
      get_fact("zconsume_bit", [source, "(p : Num)+(d : Num)", "(w : Num)-d"]),
      @tactics.assume_tac(
        at("stream_bit_bound", [source, "(p : Num)+(d : Num)"]),
      ),
      have(
        "stream_bit(\{source},(p : Num)+(d : Num)) < 4294967296",
        @int.asm_arith_tac,
      ),
      asimp([thm("zroot_bit"), thm("zval")]),
    ]),
  )
  def(
    "zpath",
    "zpath(xs,w,k,d,c) == (∀ input : \{bs}, ∀ p : Num, p+w <= 8*LENGTH(input) && le_bits(input,p,w) == k → decode_symbol(input,p,xs,15) == zsearch(input,p+d,xs,d,c))",
  )
  let _ = lemma(
    "zpath_start",
    arg + "zpath(xs,w,k,0,0)",
    rw([thm("zpath"), thm("zsearch_start"), @arith.thm("ADD_CLAUSES")]),
  )
  let req = "zpath(xs,w,k,d,c) && d < w && w <= 15 && first(xs,d+1) <= \{y}"
  let hit = "\{y} < first(xs,d+1)+count(xs,d+1)"
  let symbol = "symbol_at(xs,d+1,\{y}-first(xs,d+1),0)"
  let step = seq([
    have("(p : Num)+(d : Num)+1 <= \{bit_end} && d < 15", @int.asm_arith_tac),
    @logic.split_conjs(),
    @tactics.undisch_then(
      tm("le_bits(\{source},(p : Num),(w : Num)) == (k : Num)"),
      t => both([@equal.sym(t)]),
    ),
    get_fact("zroot_stream", [source, "(p : Num)", "(w : Num)", "(d : Num)"]),
    @tactics.first_x_assum(t => {
      guard @basics.is_forall(@kernel.concl(t)) else { return @tactics.no_tac }
      @tactics.mp_tac(specialize(t, [source, "(p : Num)"]))
    }),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([arw([]), @tactics.disch_then(t => rw([t]))]),
    ),
    get_fact("zsearch_step", [
      source,
      "(p : Num)+(d : Num)",
      "(xs : \{ns})",
      "(d : Num)",
      "(c : Num)",
    ]),
    @logic.use_eqs(t => @logic.eq_of(t, "zroot_bit")),
    arw([@arith.thm("ADD_ASSOC")]),
  ])
  let _ = lemma(
    "zpath_miss",
    vars + "\{req} && !(\{hit}) → zpath(xs,w,k,d+1,\{y})",
    seq([rw([thm("zpath")]), strip(), step]),
  )
  let _ = lemma(
    "zpath_hit",
    vars +
    "\{req} && \{hit} && \{symbol} < LENGTH(xs) → zroot_entry(word(16*\{symbol}+(d+1)),xs,w,k)",
    seq([
      rw([thm("zpath"), thm("zroot_entry")]),
      strip(),
      @tactics.disj2_tac,
      exs([
        "(d : Num)+1",
        "symbol_at((xs : \{ns}),(d : Num)+1,2*(c : Num)+zroot_bit((k : Num),d)-first(xs,d+1),0)",
      ]),
      arw([
        arith("∀ d : Num, 0 < d+1"),
        arith("∀ d : Num, ∀ w : Num, (d+1<=w) == (d<w)"),
      ]),
      strip(),
      step,
    ]),
  )
}

///|
fn root_rules() -> Unit raise {
  let a = @arith.thm
  let w = @words.thm
  let arg = "∀ ws : \{ws_ty}, ∀ a : Num, ∀ xs : \{ns}, ∀ w : Num, "
  let vars = arg + "∀ k : Num, ∀ v : Word[32], "
  let _ = lemma(
    "zroot_extend",
    vars +
    "zroot(ws,a,xs,w,k) && a+k < LENGTH(ws) && zroot_entry(v,xs,w,k) → zroot(list_update(ws,a+k,v),a,xs,w,k+1)",
    seq([
      rw([thm("zroot")]),
      strip(),
      asimp([thm("zscratch_write")]),
      @class.cond_cases_tac,
      @tactics.first(
        @list.List([
          solve(
            seq([have("(k' : Num) == (k : Num)", @int.asm_arith_tac), arw([])]),
          ),
          seq([have("(k' : Num) < (k : Num)", @int.asm_arith_tac), asimp([])]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "zroot_keep",
    vars +
    "∀ n : Num, a+n <= k && zroot(ws,a,xs,w,n) → zroot(list_update(ws,k,v),a,xs,w,n)",
    seq([
      rw([thm("zroot")]),
      strip(),
      have("!((a : Num)+(k' : Num) == (k : Num))", @int.asm_arith_tac),
      asimp([thm("el_list_update_other")]),
    ]),
  )
  let _ = lemma(
    "zroot_range",
    "∀ d : Num, ∀ c : Num, ∀ k : Num, d < 8 && c < EXP(2,d) → 2*c+zroot_bit(k,d) < EXP(2,d+1) && 2*c+zroot_bit(k,d) < 256",
    seq([
      strip(),
      have(
        "EXP(2,(d : Num)) <= EXP(2,7)",
        seq([rw([a("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      calc(),
      @tactics.mp_tac(
        @bool.conjunct2(at("zroot_digit", ["(k : Num)", "(d : Num)"])),
      ),
      rw([@equal.gsym(a("ADD1")), a("EXP")]),
      @int.asm_arith_tac,
    ]),
  )
  let packed = "(word(16*s+d) : Word[32])"
  let _ = lemma(
    "zroot_unpack",
    "∀ s : Num, ∀ d : Num, s < 318 && d <= 15 → word_and(\{packed},word(15)) == word(d) && word_jushr(\{packed},word(4)) == word(s)",
    seq([
      strip(),
      have(
        "16*(s : Num)+(d : Num) < 4294967296 && d < 16 && d < 4294967296 && s < 4294967296",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      rw([@equal.gsym(w("VAL_EQ")), thm("zmask_15"), thm("zshr_4")]),
      asimp([
        thm("zval"),
        a("DIV_MULT_ADD"),
        a("MOD_MULT_ADD"),
        a("MOD_LT"),
        a("DIV_LT"),
        arith("!(16 == 0)"),
        a("ADD_CLAUSES"),
      ]),
    ]),
  )
  let idx = "le_bits(input,p,w)"
  let entry = "EL(a+\{idx},ws)"
  let _ = lemma(
    "zroot_simulation",
    arg +
    "∀ input : \{bs}, ∀ p : Num, ∀ b : Num, zroot(ws,a,xs,w,EXP(2,w)) && LENGTH(xs) <= 318 && w <= 15 && w <= b && b <= 31 && p+b <= 8*LENGTH(input) && !(\{entry} == word(0)) → (∃ d : Num, ∃ s : Num, 0 < d && d <= w && s < LENGTH(xs) && word_and(\{entry},word(15)) == word(d) && word_jushr(\{entry},word(4)) == word(s) && decode_symbol(input,p,xs,15) == (s,p+d))",
    seq([
      rw([thm("zroot")]),
      strip(),
      @tactics.first_x_assum(t => {
        guard @basics.is_forall(@kernel.concl(t)) else {
          return @tactics.no_tac
        }
        @tactics.mp_tac(
          specialize(t, ["le_bits(\{source},(p : Num),(w : Num))"]),
        )
      }),
      arw([thm("le_bits_bound"), thm("zroot_entry")]),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      get_fact("zroot_unpack", ["(s : Num)", "(d : Num)"]),
      have("(p : Num)+(w : Num) <= \{bit_end}", @int.asm_arith_tac),
      exs(["(d : Num)", "(s : Num)"]),
      asimp([]),
    ]),
    kind="theorem",
    doc="For every available root prefix, a nonzero word gives exactly the symbol and bit count of decode_symbol. The lookup cuts leave the cursor unchanged on zero or insufficient bits.",
  )
}

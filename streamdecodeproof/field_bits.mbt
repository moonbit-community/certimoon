// A partial field occupies the low g bits. Each iteration appends
// the low t bits of the reservoir in the next t places.

///|
fn sd_field_bits() -> Unit raise {
  let a = @arith.thm
  let w = @words.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let x = word("x")
  let g = word("g")
  let i = "(i : Num)"
  let t = word("t")
  let _ = lemma(
    "sd_acc_disjoint",
    "∀ x : Word[32], ∀ y : Word[32], ∀ g : Word[32], val(g) < 32 && val(x) < EXP(2,val(g)) → " +
    "word_and(x,word_jshl(y,g)) == word(0)",
    seq([
      strip,
      @simp.asm_simp_tac(
        ths([
          w("word_jshl"),
          w("DIMINDEX_32"),
          a("MOD_LT"),
          w("WORD_EQ_BITS"),
          w("BIT_WORD_AND"),
          w("BIT_WORD_0"),
          w("BIT_WORD_SHL"),
        ]),
      ),
      @tactics.x_gen_tac(tm(i)),
      @class.asm_cases_tac(tm("val(\{g}) <= \{i}")),
      arw([]),
      @logic.have(
        "EXP(2,val(\{g})) <= EXP(2,\{i})",
        seq([rw([a("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @logic.have(
        "DIV(val(\{x}),EXP(2,\{i})) == 0",
        seq([@tactics.match_mp_tac(a("DIV_LT")), @int.asm_arith_tac]),
      ),
      arw([w("BIT_VAL"), a("ODD")]),
    ]),
  )
  let mask = "word_sub(word_jshl(word(1),t),word(1))"
  let _ = lemma(
    "sd_field_mask",
    "∀ x : Word[32], ∀ t : Word[32], val(t) <= 8 → val(word_and(x,\{mask})) == MOD(val(x),EXP(2,val(t)))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.have(
        "(\{mask} : Word[32]) == word(EXP(2,val(\{t}))-1)",
        seq([
          @tactics.mp_tac(at("sd_low_mask", ["val(\{t})"])),
          rw([w("WORD_VAL")]),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              @int.asm_arith_tac,
              @tactics.disch_then(t => rw([@equal.gsym(t), w("WORD_VAL")])),
            ]),
          ),
        ]),
      ),
      arw([thm("val_low_mask")]),
    ]),
  )
  let s = "(s : \{bs})"
  let p = "(p : Num)"
  let m = "(m : Num)"
  let b = "(b : Num)"
  let _ = lemma(
    "sd_le_cut",
    "∀ s : \{bs}, ∀ p : Num, ∀ m : Num, ∀ b : Num, b <= m → " +
    "MOD(le_bits(s,p,m),EXP(2,b)) == le_bits(s,p,b) && DIV(le_bits(s,p,m),EXP(2,b)) == le_bits(s,p+b,m-b)",
    seq([
      strip,
      @tactics.mp_tac(at("store_read_split", [b, s, p, "\{m}-\{b}"])),
      @logic.have("\{b}+(\{m}-\{b}) == \{m}", @int.asm_arith_tac),
      arw([]),
      @tactics.disch_tac,
      @logic.have(
        "!(EXP(2,\{b}) == 0)",
        seq([@tactics.mp_tac(at("le_bits_bound", [b, s, p])), @int.arith_tac]),
      ),
      @simp.asm_simp_tac(
        ths([
          a("MOD_MULT_ADD"),
          a("DIV_MULT_ADD"),
          a("MOD_LT"),
          a("DIV_LT"),
          thm("le_bits_bound"),
          a("ADD_CLAUSES"),
        ]),
      ),
    ]),
  )
  let r = word("r")
  let acc = word("a")
  let low = "word_and(\{r},word_sub(word_jshl(word(1),\{t}),word(1)))"
  let shift = "word_jshl(\{low},\{g})"
  let hi = "le_bits(\{s},\{p}+val(\{g}),val(\{t}))"
  let _ = lemma(
    "sd_field_join",
    "∀ s : \{bs}, ∀ p : Num, ∀ a : Word[32], ∀ r : Word[32], ∀ g : Word[32], ∀ t : Word[32], ∀ w : Word[32], " +
    "val(a) == le_bits(s,p,val(g)) && val(r) == le_bits(s,p+val(g),val(w)) && val(t) <= val(w) && val(w) <= 8 && val(g)+val(t) <= 16 → " +
    "val(word_or(a,\{shift})) == le_bits(s,p,val(g)+val(t)) && val(word_jushr(r,t)) == le_bits(s,p+(val(g)+val(t)),val(w)-val(t))",
    seq([
      strip,
      @logic.have(
        "val(\{g}) < 32 && val(\{t}) < 32 && val(\{t}) <= 8",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      sd_fact(
        "sd_le_cut",
        [s, "\{p}+val(\{g})", "val(\{word("w")})", "val(\{t})"],
        arw([]),
      ),
      sd_fact("sd_acc_disjoint", [acc, low, g], arw([thm("le_bits_bound")])),
      @logic.have(
        "EXP(2,val(\{g})+val(\{t})) <= 65536",
        seq([
          @tactics.mp_tac(
            @bool.ispecl(
              @list.List([tm("2"), tm("val(\{g})+val(\{t})"), tm("16")]),
              a("LE_EXP"),
            ),
          ),
          calc,
          arw([]),
        ]),
      ),
      @logic.have(
        "EXP(2,val(\{g}))*\{hi} < 4294967296",
        seq([
          @tactics.mp_tac(at("le_bits_bound", ["val(\{g})+val(\{t})", s, p])),
          rw([thm("store_read_split")]),
          @int.asm_arith_tac,
        ]),
      ),
      @simp.asm_simp_tac(
        ths([
          w("VAL_WORD_OR_DISJOINT"),
          thm("val_jshl"),
          thm("val_jushr"),
          thm("sd_field_mask"),
          a("MOD_LT"),
          a("ADD_ASSOC"),
          thm("store_read_split"),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
let sd_cursor_vars : String = "∀ c : \{bs}, ∀ input : \{bs}, ∀ p : Num, ∀ need : Word[32], ∀ len : Word[32], " +
  "∀ u : Word[32], ∀ r : Word[32], ∀ w : Word[32], ∀ a : Word[32], ∀ g : Word[32], "

///|
let sd_cursor = "sd_fcursor(c,input,p,need,len,u,r,w,a,g)"

///|
fn sd_field_cursor() -> Unit raise {
  let c = "(c : \{bs})"
  let input = "(input : \{bs})"
  let s = "APPEND(\{c},\{input})"
  let p = "(p : Num)"
  let n = word("need")
  let len = word("len")
  let u = word("u")
  let r = word("r")
  let w = word("w")
  let g = word("g")
  let a = word("a")
  let t = "sd_fpart(\{n},\{g},\{w})"
  let mask = "word_sub(word_jshl(word(1),\{t}),word(1))"
  let result = "word_or(\{a},word_jshl(word_and(\{r},\{mask}),\{g}))"
  let acc = "word_add(\{g},\{t})"
  let remaining = "word_sub(\{w},\{t})"
  let val_eq = @equal.gsym(@words.thm("VAL_EQ"))
  let z = @words.thm("VAL_WORD_0")
  let _ = lemma(
    "sd_part_count",
    "∀ need : Word[32], ∀ g : Word[32], ∀ w : Word[32], val(g) < val(need) && !(w == word(0)) → " +
    "0 < val(\{t}) && val(\{t}) <= val(w) && val(g)+val(\{t}) <= val(need)",
    seq([
      rw([val_eq, z]),
      strip,
      @logic.have("val(\{g}) <= val(\{n})", @int.asm_arith_tac),
      @simp.asm_simp_tac(
        ths([thm("sd_fpart"), thm("val_ugt"), thm("val_sub_nowrap")]),
      ),
      @class.cond_cases_tac,
      @simp.asm_simp_tac(ths([thm("val_sub_nowrap")])),
      @int.asm_arith_tac,
    ]),
  )
  def(
    "sd_fcursor",
    "sd_fcursor(\{c},\{input},\{p},\{n},\{len},\{u},\{r},\{w},\{a},\{g}) == " +
    "(val(need) <= 16 && val(g) <= val(need) && val(w) <= 8 && val(u) <= val(len) && val(len) == LENGTH(input) && " +
    "p+val(g)+val(w) == 8*(LENGTH(c)+val(u)) && val(a) == le_bits(APPEND(c,input),p,val(g)) && val(r) == le_bits(APPEND(c,input),p+val(g),val(w)))",
  )
  let _ = lemma(
    "sd_frefill",
    sd_cursor_vars +
    "\{sd_cursor} && w == word(0) && !(len == u) → " +
    "sd_fcursor(c,input,p,need,len,word_add(u,word(1)),word_zx(EL(val(u),input)),word(8),a,g)",
    seq([
      rw([thm("sd_fcursor")]),
      strip,
      @logic.subst_only("w"),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(ths([z, @arith.thm("ADD_CLAUSES")])),
      ),
      @logic.have(
        "val(\{u}) < val(\{len})",
        seq([
          @tactics.undisch_tac(tm("!(\{len} == \{u})")),
          rw([val_eq]),
          @int.asm_arith_tac,
        ]),
      ),
      sd_fact("val_add_one", [u, len], arw([])),
      arw([thm("val_byte_zx")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      arw([
        thm("store_read8"),
        thm("zbyte"),
        @lists.thm("EL_APPEND"),
        arith("∀ a : Num, ∀ b : Num, !(a+b < a) && a+b-a == b"),
      ]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_fconsume",
    "∀ k : Num, " +
    sd_cursor_vars +
    "\{sd_cursor} && val(g) < val(need) && !(w == word(0)) && val(need) <= val(g)+SUC(k) → " +
    "sd_fcursor(c,input,p,need,len,u,word_jushr(r,\{t}),\{remaining},\{result},\{acc}) && val(\{remaining}) < 8 && val(need) <= val(\{acc})+k",
    seq([
      rw([thm("sd_fcursor")]),
      strip,
      sd_fact("sd_part_count", [n, g, w], arw([])),
      sd_fact(
        "sd_field_join",
        [s, p, a, r, g, t, w],
        seq([arw([]), @int.asm_arith_tac]),
      ),
      sd_fact("val_add_nowrap", [g, t], @int.asm_arith_tac),
      sd_fact("val_sub_nowrap", [w, t], arw([])),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_field_result() -> Unit raise {
  let initial = [
    "(c : \{bs})",
    "(input : \{bs})",
    "(p : Num)",
    word("need"),
    word("len"),
  ]
  let live = ["u", "r", "w", "a", "g"].map(word)
  let args = initial + live
  let bound = "val(need) <= val(g)+k"
  let result = "sd_field_out(c,input,p,need,len,sd_fread(k,need,len,input,u,r,w,a,g))"
  let claim = "\{sd_cursor} && val(w) < 8 && \{bound} → \{result}"
  let stop = "word_ule(need,g) || (w == word(0) && len == u)"
  let ty = "(Word[32],Word[32],Word[32],Word[32],Word[32])"
  let k = "(k : Num)"
  let need = word("need")
  let u = word("u")
  let w = word("w")
  let g = word("g")
  let len = word("len")
  let input = "(input : \{bs})"
  def(
    "sd_field_out",
    "sd_field_out(\{initial.join(",")},(out : \{ty})) == " +
    "(∃ u : Word[32], ∃ r : Word[32], ∃ w : Word[32], ∃ a : Word[32], ∃ g : Word[32], " +
    "out == (u,r,w,a,g) && \{sd_cursor} && val(w) < 8 && (g == need || (w == word(0) && len == u)))",
  )
  let _ = lemma(
    "sd_fcursor_le",
    sd_cursor_vars + "\{sd_cursor} → val(g) <= val(need)",
    seq([rw([thm("sd_fcursor")]), strip, arw([])]),
  )
  let _ = lemma(
    "sd_fread_done",
    "∀ k : Num, " +
    sd_cursor_vars +
    "\{sd_cursor} && val(w) < 8 && (\{stop}) → \{result}",
    seq([
      strip,
      sd_fact("sd_fcursor_le", args, arw([])),
      sd_fact("sd_fread_stop", [k, need, len, input] + live, arw([])),
      rw([thm("sd_field_out")]),
      sd_witness(live),
      arw([]),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ule")]))),
      rw([@equal.gsym(@words.thm("VAL_EQ"))]),
      @int.asm_arith_tac,
    ]),
  )
  let step = (xs : Array[String]) => {
    let us = xs[0]
    let rs = xs[1]
    let ws = xs[2]
    let t = "sd_fpart(\{need},\{g},\{ws})"
    let a = word("a")
    let mask = "word_sub(word_jshl(word(1),\{t}),word(1))"
    let ys = [
      us,
      "word_jushr(\{rs},\{t})",
      "word_sub(\{ws},\{t})",
      "word_or(\{a},word_jshl(word_and(\{rs},\{mask}),\{g}))",
      "word_add(\{g},\{t})",
    ]
    seq([
      @tactics.first_assum(t => {
        @tactics.match_mp_tac(
          @bool.ispecl(@list.List((initial + ys).map(tm)), t),
        )
      }),
      @tactics.match_mp_tac(at("sd_fconsume", [k] + initial + xs)),
      arw([]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ])
  }
  let filled = [
    "word_add(\{u},word(1))",
    "(word_zx(EL(val(\{u}),\{input})) : Word[32])",
    word("word(8)"),
    word("a"),
    g,
  ]
  let condition = "word_ule(\{need},\{g}) || (\{w} == word(0) && \{len} == \{u})"
  let base = seq([
    strip,
    @tactics.match_mp_tac(thm("sd_fread_done")),
    arw([thm("val_ule")]),
    @int.asm_arith_tac,
  ])
  let induct = seq([
    gen,
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    @tactics.thenl(
      @class.asm_cases_tac(tm(condition)),
      @list.List([
        seq([@tactics.match_mp_tac(thm("sd_fread_done")), arw([])]),
        seq([
          @logic.have(
            "val(\{g}) < val(\{need})",
            seq([
              @tactics.undisch_tac(tm("!(\{condition})")),
              rw([thm("val_ule")]),
              @int.arith_tac,
            ]),
          ),
          arw([thm("sd_fread")]),
          @tactics.thenl(
            @class.cond_cases_tac,
            @list.List([
              seq([
                @logic.have(
                  "!(\{len} == \{u})",
                  seq([
                    @tactics.undisch_tac(tm("!(\{condition})")),
                    arw([]),
                    @tactics.match_accept_tac(
                      @class.taut(tm("!(a || b) → !b")),
                    ),
                  ]),
                ),
                sd_fact("sd_frefill", args, arw([])),
                step(filled),
              ]),
              step(live),
            ]),
          ),
        ]),
      ]),
    ),
  ])
  let _ = lemma(
    "sd_fread_correct",
    "∀ k : Num, " + sd_cursor_vars + claim,
    @tactics.thenl(@nums.induct_tac, @list.List([base, induct])),
    kind="theorem",
  )
  let _ = lemma(
    "sd_field_correct",
    sd_cursor_vars +
    "\{sd_cursor} && val(w) < 8 → " +
    result.replace_all(old="sd_fread(k,", new="sd_fread(val(need),"),
    seq([
      strip,
      @tactics.match_mp_tac(thm("sd_fread_correct")),
      arw([]),
      @int.arith_tac,
    ]),
    kind="theorem",
  )
}

// The code and its depth identify a bit prefix. A miss at the current
// depth extends dec_misses, a hit fixes the symbol for every extension.

///|
let sd_search_vars : String = "∀ rows : \{bs}, ∀ lens : \{sd_ns}, ∀ limit : Num, ∀ cap : Word[32], " +
  sd_hvars

///|
let sd_search_table = "sd_search_table(rows,lens,limit,cap)"

///|
let sd_search_term = "sd_search(k,len,input,rows,cap,u,r,w,a,g)"

///|
let sd_search_result = "sd_hout(lens,limit,c,input,p,len,\{sd_search_term})"

///|
let sd_search_pre : String = "\{sd_search_table} && \{sd_hcursor} && val(w) < 8 && " +
  "dec_misses(val(g),APPEND(c,input),p,lens) && val(g) <= sd_search_limit(lens,limit) && val(g)+k == 15"

///|
let sd_search_ty = "(Word[32],Word[32],Word[32],Word[32],Word[32],Word[32])"

///|
fn sd_search_rows() -> Unit raise {
  let rows = "(rows : \{bs})"
  let xs = "(lens : \{sd_ns})"
  let limit = "(limit : Num)"
  let cap = word("cap")
  let g = word("g")
  let c = "(c : \{bs})"
  let input = "(input : \{bs})"
  let p = "(p : Num)"
  let stop = "sd_search_limit(\{xs},\{limit})"
  let d = "val(\{g})"
  let code = "val(\{word("a")})"
  let first = "first(\{xs},\{d})"
  let rank = "\{code}-\{first}"
  let hit = "\{first} <= \{code} && \{code} < \{first}+count(\{xs},\{d})"
  let symbol = "word(symbol_at(\{xs},\{d},\{rank},0))"
  let prev = "(j : Num)"
  let regs = ["u", "r", "w", "a", "g"].map(word)
  def(
    "sd_search_table",
    "sd_search_table(\{rows},\{xs},\{limit},\{cap}) == " +
    "(sd_canonical(rows,0,lens,limit) && 1 <= limit && limit <= 15 && LENGTH(lens) <= val(cap) && val(cap) <= 288)",
  )
  let _ = lemma(
    "sd_limit_bound",
    "∀ lens : \{sd_ns}, ∀ limit : Num, 1 <= limit → \{stop} <= limit",
    seq([
      rw([thm("sd_search_limit")]),
      strip,
      @class.cond_cases_tac,
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_search_top",
    "∀ rows : \{bs}, ∀ lens : \{sd_ns}, ∀ limit : Num, ∀ cap : Word[32], ∀ g : Word[32], " +
    "\{sd_search_table} → (\{stop} <= limit && limit <= 15 && (word_uge(g,word(sd_at(rows,0))) == (\{stop} <= val(g))))",
    seq([
      rw([thm("sd_search_table"), thm("sd_canonical")]),
      strip,
      sd_fact("sd_limit_bound", [xs, limit], arw([])),
      sd_fact("sd_val_word", [stop], @int.asm_arith_tac),
      arw([thm("val_uge")]),
      @int.arith_tac,
    ]),
  )
  let misses = "dec_misses(val(g),APPEND(c,input),p,lens)"
  def(
    "sd_hout",
    "sd_hout(\{xs},\{limit},\{c},\{input},\{p},\{word("len")},(out : \{sd_search_ty})) == " +
    "(∃ u : Word[32], ∃ r : Word[32], ∃ w : Word[32], ∃ a : Word[32], ∃ g : Word[32], " +
    "\{sd_hcursor} && val(w) < 8 && val(g) <= sd_search_limit(lens,limit) && " +
    "((out == (u,r,w,a,g,\{sd_hbad}) && val(g) == sd_search_limit(lens,limit) && \{misses}) || " +
    "(out == (u,r,w,a,g,\{sd_hshort}) && val(g) < sd_search_limit(lens,limit) && w == word(0) && len == u && \{misses}) || " +
    "(out == (u,r,w,a,g,\{symbol}) && 0 < val(g) && dec_misses(val(g)-1,APPEND(c,input),p,lens) && \{hit})))",
  )
  let cont = "sd_hout(lens,limit,c,input,p,len,rest)"
  let result = "sd_hout(lens,limit,c,input,p,len,sd_lookup(rows,cap,u,r,w,a,g,rest))"
  let _ = lemma(
    "sd_search_probe",
    sd_search_vars +
    "∀ j : Num, ∀ rest : \{sd_search_ty}, " +
    "\{sd_search_table} && \{sd_hcursor} && val(w) < 8 && val(g) == j+1 && val(g) <= \{stop} && " +
    "dec_misses(j,APPEND(c,input),p,lens) && (\{misses} → \{cont}) → \{result}",
    seq([
      strip,
      sd_fact("sd_search_top", [rows, xs, limit, cap, g], arw([])),
      sd_fact(
        "sd_lookup_correct",
        [rows, xs, limit, g, cap] +
        regs[:4].to_owned() +
        ["(rest : \{sd_search_ty})"],
        seq([
          @tactics.undisch_tac(
            tm("sd_search_table(\{rows},\{xs},\{limit},\{cap})"),
          ),
          rw([thm("sd_search_table")]),
          strip,
          arw([]),
          @int.asm_arith_tac,
        ]),
      ),
      arw([]),
      @tactics.thenl(
        @class.cond_cases_tac,
        @list.List([
          seq([
            rw([thm("sd_hout")]),
            sd_witness(regs),
            arw([]),
            @logic.have("\{prev}+1-1 == j && 0 < j+1", @int.arith_tac),
            @logic.split_conjs(),
            arw([]),
          ]),
          seq([
            @tactics.first_assum(@tactics.match_mp_tac),
            @tactics.undisch_tac(
              tm(
                "sd_hcursor(\{c},\{input},\{p},\{word("len")},\{regs.join(",")})",
              ),
            ),
            rw([thm("sd_hcursor")]),
            strip,
            @tactics.undisch_tac(
              tm(
                "!(first(\{xs},\{prev}+1) <= \{code} && \{code} < first(\{xs},\{prev}+1)+count(\{xs},\{prev}+1))",
              ),
            ),
            arw([arith("∀ j : Num, j+1 == SUC(j)"), thm("dec_misses")]),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn sd_search_induction() -> Unit raise {
  let rows = "(rows : \{bs})"
  let xs = "(lens : \{sd_ns})"
  let limit = "(limit : Num)"
  let cap = word("cap")
  let c = "(c : \{bs})"
  let input = "(input : \{bs})"
  let p = "(p : Num)"
  let len = word("len")
  let u = word("u")
  let g = word("g")
  let k = "(k : Num)"
  let env = [rows, xs, limit, cap, c, input, p, len]
  let regs = ["u", "r", "w", "a", "g"].map(word)
  let filled = [
    "word_add(\{u},word(1))",
    "(word_zx(EL(val(\{u}),\{input})) : Word[32])",
    word("word(8)"),
    word("a"),
    g,
  ]
  let top = sd_fact("sd_search_top", [rows, xs, limit, cap, g], arw([]))
  let stop = "sd_search_limit(\{xs},\{limit})"
  let bad = seq([
    rw([thm("sd_hout")]),
    sd_witness(regs),
    arw([]),
    @logic.have("val(\{g}) == \{stop}", @int.asm_arith_tac),
    arw([]),
  ])
  let base = seq([strip, top, rw([thm("sd_search")]), bad])
  let step = (before : Array[String]) => {
    let next = sd_hbit(before[0], before[1], before[2], before[3], before[4])
    let more = "sd_search(\{k},\{len},\{input},\{rows},\{cap},\{next.join(",")})"
    seq([
      sd_fact(
        "sd_hconsume",
        [c, input, p, len] + before,
        seq([
          arw([]),
          @tactics.conv_tac(@words.word_reduce_conv),
          rw([]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.match_mp_tac(
        at("sd_search_probe", env + next + ["val(\{g})", more]),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
      ),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.disch_tac,
      @tactics.first_assum(t => {
        @tactics.match_mp_tac(@bool.ispecl(@list.List((env + next).map(tm)), t))
      }),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          @tactics.first_assum(t => @tactics.accept_tac(t)),
          @int.asm_arith_tac,
        ]),
      ),
    ])
  }
  let more = seq([
    strip,
    top,
    arw([thm("sd_search")]),
    @tactics.thenl(
      @class.cond_cases_tac,
      @list.List([
        bad,
        @tactics.thenl(
          @class.cond_cases_tac,
          @list.List([
            @tactics.thenl(
              @class.cond_cases_tac,
              @list.List([
                seq([
                  rw([thm("sd_hout")]),
                  sd_witness(regs),
                  arw([]),
                  @logic.have("val(\{g}) < \{stop}", @int.asm_arith_tac),
                  arw([]),
                ]),
                seq([
                  sd_fact("sd_hrefill", [c, input, p, len] + regs, arw([])),
                  step(filled),
                ]),
              ]),
            ),
            step(regs),
          ]),
        ),
      ]),
    ),
  ])
  let _ = lemma(
    "sd_search_induction",
    "∀ k : Num, " +
    sd_search_vars +
    "\{sd_search_pre} → \{sd_search_result}",
    @tactics.thenl(@nums.induct_tac, @list.List([base, more])),
  )
  let _ = lemma(
    "sd_search_correct",
    sd_search_vars +
    sd_search_pre.replace_all(old=" && val(g)+k == 15", new="") +
    " → " +
    sd_search_result.replace_all(old="sd_search(k,", new="sd_search(15-val(g),"),
    seq([
      strip,
      @tactics.match_mp_tac(
        at("sd_search_induction", ["15-val(\{g})"] + env + regs),
      ),
      top,
      arw([]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
}

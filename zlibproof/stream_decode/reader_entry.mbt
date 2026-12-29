// Reconcile the already consumed part of the slice with the full slice
// passed to the native field and Huffman readers. All previously tested
// depths must still miss when the unconsumed bytes become visible.

///|
fn sd_reader_entry() -> Unit raise {
  let s = "(state : \{bs})"
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let n = "(n : Num)"
  let xs = "(lens : \{sd_ns})"
  let _ = lemma(
    "sd_misses_append",
    "∀ n : Num, ∀ c : \{bs}, ∀ z : \{bs}, ∀ p : Num, ∀ lens : \{sd_ns}, " +
    "p+n <= 8*LENGTH(c) → (dec_misses(n,APPEND(c,z),p,lens) == dec_misses(n,c,p,lens))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("dec_misses")]),
        seq([
          gen,
          @tactics.disch_tac,
          @logic.have("\{p}+\{n} <= 8*LENGTH(\{c})", @int.asm_arith_tac),
          @simp.asm_simp_tac(ths([thm("dec_misses"), thm("dec_prefix_bits")])),
        ]),
      ]),
    ),
  )
  let basic = "∀ state : \{bs}, ∀ c : \{bs}, ∀ p : Num, "
  let _ = lemma(
    "sd_reader_start",
    basic +
    "∀ n : Num, ∀ lens : \{sd_ns}, ∀ limit : Num, " +
    "sd_at(state,64) == 0 && sd_at(state,68) == 0 && sd_at(state,72) == 0 && sd_at(state,76) == 0 && p <= 8*LENGTH(c) && 0 < limit → " +
    "sd_field_prefix(state,c,p,p,n) && sd_code_prefix(state,c,p,p,lens,limit)",
    seq([
      strip,
      arw([
        thm("sd_field_prefix"),
        thm("sd_code_prefix"),
        thm("fixed_prefix"),
        thm("dec_misses"),
        thm("le_bits"),
        @arith.thm("ADD_CLAUSES"),
      ]),
    ]),
    kind="theorem",
  )
  let q = "(q : Num)"
  let input = "(input : \{bs})"
  let len = word("len")
  let u = word("word(sd_at(\{s},0))")
  let used = "sd_at(\{s},0)"
  let width = "sd_at(\{s},52)"
  let split = "APPEND(\{c},take(\{used},\{input}))"
  let vars = basic + "∀ q : Num, ∀ input : \{bs}, ∀ len : Word[32], "
  let cursor = "sd_reader_input(\{s},\{c},\{q},\{input},\{len})"
  def(
    "sd_reader_input",
    "\{cursor} == (" +
    "sd_at(state,0) <= val(len) && val(len) == LENGTH(input) && sd_at(state,52) < 8 && " +
    "q+sd_at(state,52) == 8*LENGTH(\{split}) && sd_at(state,48) == le_bits(\{split},q,sd_at(state,52)))",
  )
  let _ = lemma(
    "sd_reader_slice",
    "∀ c : \{bs}, ∀ input : \{bs}, ∀ i : Num, ∀ p : Num, ∀ n : Num, ∀ lens : \{sd_ns}, " +
    "p+n <= 8*LENGTH(APPEND(c,take(i,input))) → " +
    "le_bits(APPEND(c,input),p,n) == le_bits(APPEND(c,take(i,input)),p,n) && " +
    "fixed_prefix(n,APPEND(c,input),p) == fixed_prefix(n,APPEND(c,take(i,input)),p) && " +
    "(dec_misses(n,APPEND(c,input),p,lens) == dec_misses(n,APPEND(c,take(i,input)),p,lens))",
    seq([
      gen,
      @tactics.disch_tac,
      sd_fact(
        "dec_prefix_bits",
        [
          n,
          "APPEND(\{c},take((i : Num),\{input}))",
          "drop((i : Num),\{input})",
          p,
        ],
        arw([]),
      ),
      sd_fact(
        "sd_misses_append",
        [
          n,
          "APPEND(\{c},take((i : Num),\{input}))",
          "drop((i : Num),\{input})",
          p,
          xs,
        ],
        arw([]),
      ),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(
          ths([@equal.gsym(@lists.thm("APPEND_ASSOC")), thm("bulk_join")]),
        ),
      ),
      arw([]),
    ]),
  )
  for field in [true, false] {
    let depth = if field { "sd_at(\{s},68)" } else { "sd_at(\{s},76)" }
    let regs = [
      u,
      word("word(sd_at(\{s},48))"),
      word("word(\{width})"),
      word(if field { "word(sd_at(\{s},64))" } else { "word(sd_at(\{s},72))" }),
      word("word(\{depth})"),
    ]
    let req = if field {
      "∀ need : Word[32], \{cursor} && val(need) <= 16 && sd_field_prefix(state,\{split},p,q,val(need))"
    } else {
      "∀ lens : \{sd_ns}, ∀ limit : Num, \{cursor} && limit <= 15 && sd_code_prefix(state,\{split},p,q,lens,limit)"
    }
    let claim = if field {
      "sd_fcursor(c,input,p,need,len,\{regs.join(",")}) && val(\{regs[2]}) < 8"
    } else {
      "sd_hcursor(c,input,p,len,\{regs.join(",")}) && val(\{regs[2]}) < 8 && " +
      "dec_misses(val(\{regs[4]}),APPEND(c,input),p,lens) && val(\{regs[4]}) <= sd_search_limit(lens,limit)"
    }
    let lens = if field { "(NIL : \{sd_ns})" } else { xs }
    let _ = lemma(
      if field {
        "sd_field_entry"
      } else {
        "sd_symbol_entry"
      },
      vars + req + " → " + claim,
      seq([
        rw([
          thm("sd_reader_input"),
          thm(if field { "sd_field_prefix" } else { "sd_code_prefix" }),
        ]),
        gen,
        @tactics.disch_tac,
        @logic.have("\{used} <= LENGTH(\{input})", @int.asm_arith_tac),
        @logic.split_conjs(),
        sd_fact(
          "sd_reader_slice",
          [c, input, used, p, depth, lens],
          @int.asm_arith_tac,
        ),
        sd_fact(
          "sd_reader_slice",
          [c, input, used, q, width, lens],
          @int.asm_arith_tac,
        ),
        @logic.have(
          "\{q}+\{width} == 8*(LENGTH(\{c})+\{used})",
          seq([
            @tactics.undisch_tac(tm("\{q}+\{width} == 8*LENGTH(\{split})")),
            @simp.asm_simp_tac(
              ths([@lists.thm("LENGTH_APPEND"), thm("length_take")]),
            ),
          ]),
        ),
        @logic.subst_only("q"),
        rw([
          thm(if field { "sd_fcursor" } else { "sd_hcursor" }),
          thm("sd_cell_val"),
        ]),
        @logic.use_eqs(t => @logic.eq_of(t, "dec_misses")),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(@tactics.first_assum(t => @tactics.accept_tac(t))),
        @int.asm_arith_tac,
      ]),
      kind="theorem",
    )
  }
}

///|
/// The caller can discard the unconsumed suffix, even if a fresh call
/// will offer a different suffix. Recover the postcondition with the
/// input ending at the first unread byte.
fn sd_reader_cut() -> Unit raise {
  let c = "(c : \{bs})"
  let input = "(input : \{bs})"
  let p = "(p : Num)"
  let len = word("len")
  let u = word("u")
  let xs = "(lens : \{sd_ns})"
  let d = "val(\{word("g")})"
  let w = "val(\{word("w")})"
  let i = "val(\{u})"
  let head = "take(\{i},\{input})"
  let slice = "APPEND(\{c},\{head})"
  let regs = ["u", "r", "w", "a", "g"].map(word)
  for field in [true, false] {
    let name = if field { "sd_fcursor" } else { "sd_hcursor" }
    let vars = if field { sd_cursor_vars } else { sd_hvars }
    let cursor = if field { sd_cursor } else { sd_hcursor }
    let after = cursor
      .replace_all(old="c,input,", new="c,take(val(u),input),")
      .replace_all(old=",len,u,", new=",u,u,")
    let prefix = if field { "" } else { "∀ lens : \{sd_ns}, " }
    let extra = if field {
      ""
    } else {
      " && (dec_misses(\{d},\{slice},p,lens) == dec_misses(\{d},APPEND(c,input),p,lens)) && " +
      "(dec_misses(\{d}-1,\{slice},p,lens) == dec_misses(\{d}-1,APPEND(c,input),p,lens))"
    }
    let lens = if field { "(NIL : \{sd_ns})" } else { xs }
    let bits = [[p, d], ["\{p}+\{d}", w]]
    if !field {
      bits.push([p, "\{d}-1"])
    }
    let _ = lemma(
      name + "_cut",
      vars + prefix + "\{cursor} → \{after}\{extra}",
      seq([
        rw([thm(name)]),
        strip,
        @logic.have("\{i} <= LENGTH(\{input})", @int.asm_arith_tac),
        @logic.have(
          "LENGTH(\{head}) == \{i}",
          @simp.asm_simp_tac(ths([thm("length_take")])),
        ),
        @logic.have(
          "LENGTH(\{slice}) == LENGTH(\{c})+\{i}",
          arw([@lists.thm("LENGTH_APPEND")]),
        ),
        seq(
          bits.map(pair => {
            sd_fact(
              "sd_reader_slice",
              [c, input, i, pair[0], pair[1], lens],
              @int.asm_arith_tac,
            )
          }),
        ),
        arw([@arith.thm("LE_REFL")]),
      ]),
    )
  }
  let field = "sd_fread(val(need),need,len,input,u,r,w,a,g)"
  let prefix = "c,take(val(FST(out)),input),p,need,FST(out),out"
  let _ = lemma(
    "sd_field_out_cut",
    "∀ c : \{bs}, ∀ input : \{bs}, ∀ p : Num, ∀ need : Word[32], ∀ len : Word[32], ∀ out : (Word[32],Word[32],Word[32],Word[32],Word[32]), " +
    "sd_field_out(c,input,p,need,len,out) → sd_field_out(\{prefix})",
    seq([
      rw([thm("sd_field_out")]),
      strip,
      sd_fact(
        "sd_fcursor_cut",
        [c, input, p, word("need"), len] + regs,
        @tactics.first_assum(t => @tactics.accept_tac(t)),
      ),
      sd_witness(regs),
      @logic.subst_only("out"),
      rw([@pair.thm("FST")]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@tactics.first_assum(t => @tactics.accept_tac(t))),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_field_consumed",
    sd_cursor_vars +
    "\{sd_cursor} && val(w) < 8 → sd_field_out(\{prefix.replace_all(old="out",new=field)})",
    seq([
      strip,
      @tactics.match_mp_tac(thm("sd_field_out_cut")),
      @tactics.exists_tac(tm(len)),
      @tactics.match_mp_tac(thm("sd_field_correct")),
      arw([]),
    ]),
    kind="theorem",
  )
  let clauses = "∀ lens : \{sd_ns}, ∀ limit : Num, ∀ c : \{bs}, ∀ input : \{bs}, ∀ p : Num, ∀ len : Word[32], ∀ out : \{sd_search_ty}, "
  let cut = "lens,limit,c,take(val(FST(out)),input),p,FST(out),out"
  let _ = lemma(
    "sd_hout_cut",
    clauses + "sd_hout(lens,limit,c,input,p,len,out) → sd_hout(\{cut})",
    seq([
      rw([thm("sd_hout")]),
      strip,
      sd_fact(
        "sd_hcursor_cut",
        [c, input, p, len] + regs + [xs],
        @tactics.first_assum(t => @tactics.accept_tac(t)),
      ),
      sd_witness(regs),
      @logic.subst_only("out"),
      rw([@pair.thm("FST")]),
      @logic.use_eqs(t => @logic.eq_of(t, "dec_misses")),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@tactics.first_assum(t => @tactics.accept_tac(t))),
      arw([]),
    ]),
  )
  let result = "sd_search(15-val(g),len,input,rows,cap,u,r,w,a,g)"
  let before = sd_search_pre.replace_all(old=" && val(g)+k == 15", new="")
  let _ = lemma(
    "sd_symbol_consumed",
    sd_search_vars +
    "sd_alphabet(lens,limit) && \{before} → sd_symbol_out(\{cut.replace_all(old="out",new=result)})",
    seq([
      strip,
      @tactics.match_mp_tac(thm("sd_hout_sound")),
      arw([]),
      @tactics.match_mp_tac(thm("sd_hout_cut")),
      @tactics.exists_tac(tm(len)),
      @tactics.match_mp_tac(thm("sd_search_correct")),
      arw([]),
    ]),
    kind="theorem",
  )
}

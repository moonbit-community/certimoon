// Verified builder for LSB-first Huffman root lookup tables (`fast_root`, func 2,
// and its wrapper `fast_root_entry`, func 26). Any nonzero 16-bit entry
// `(sym << 4) | depth` soundly predicts `decode_symbol(c, p, lens, 15)`.

///|
let sd_fr_params : Array[String] = ["p", "roff", "toff", "rbits"]

///|
let sd_fr_root_addr = "word_add(\{word("p")},\{word("roff")})"

///|
let sd_fr_tab_addr = "word_add(\{word("p")},\{word("toff")})"

///|
let sd_fr_guard : String = "1 <= val(\{word("rbits")}) && val(rbits) <= 9 && " +
  "val(\{word("p")})+val(\{word("roff")})+2*EXP(2,val(rbits)) <= 4294967296 && " +
  "val(p)+val(\{word("toff")})+LENGTH((rows : \{bs})) <= 4294967296 && " +
  "LENGTH((root : \{bs})) == 2*EXP(2,val(rbits)) && " +
  "192+2*LENGTH((lens : \{sd_ns})) <= LENGTH(rows) && LENGTH(lens) <= 288 && " +
  "sd_alphabet(lens,15) && sd_canonical(rows,0,lens,15)"

///|
fn sd_fr_mem(root : String) -> String {
  region([
    "pts(val(\{sd_fr_root_addr}),\{root})",
    "pts(val(\{sd_fr_tab_addr}),(rows : \{bs}))",
  ])
}

///|
fn sd_fast_root_contract() -> Contract {
  let post = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => ∃ root1 : \{bs}, " +
    "sd_root_valid(root1,(lens : \{sd_ns}),val(\{word("rbits")})) && (\{sd_fr_mem("root1")})(gs,ms,h)"
  exact_contract(
    2,
    sd_fr_params,
    ["root : " + bs, "rows : " + bs, "lens : " + sd_ns],
    sd_fr_params,
    [],
    sd_fr_mem("(root : \{bs})"),
    post,
    req=sd_fr_guard,
  )
}

///|
/// Existentially hide a list of free ghost variables from a Piece's precondition
/// using `sd_total_hide` (valid whenever the step bound does not depend on them).
fn Piece::hide_vars(self : Piece, vars : Array[String]) -> Piece raise {
  let mut safe = self.safe
  let mut total = @logic.total_g(self.safe, self.term)
  let free = vars.map(v => tm("(\{v})"))
  for x in free.rev() {
    let sa = parts(@kernel.concl(safe))
    let spp = @kernel.mk_abs(x, sa[5])
    let sclause = @bool.ispecl(
      @list.List(sa[:5].to_owned() + [spp] + sa[6:].to_owned()),
      thm("sl_ex_g"),
    )
    safe = @bool.mp(normal(sclause), @bool.gen(x, safe))
    let a = parts(@kernel.concl(total))
    let pp = @kernel.mk_abs(x, a[5])
    let clause = @bool.ispecl(
      @list.List(a[:5].to_owned() + [pp] + a[6:].to_owned()),
      thm("sd_total_hide"),
    )
    total = @bool.mp(normal(clause), @bool.gen(x, total))
  }
  let original = parts(@kernel.concl(self.safe))
  let (existing_params, pred) = @basics.strip_abs(original[5])
  let (params, body) = if existing_params.length() == 5 {
    (existing_params, pred)
  } else {
    let sp = @list.List([
      tm("(vs : List[Value])"),
      tm("(lc : List[Value])"),
      tm("(gs : List[Value])"),
      tm("(ms : Num)"),
      tm("(h : \{heap})"),
    ])
    (sp, @basics.list_mk_comb(original[5], sp))
  }
  let target_pre = @basics.list_mk_abs(
    params,
    @bool.list_mk_exists(@list.List(free), body),
  )
  let sa = parts(@kernel.concl(safe))
  sa[5] = target_pre
  let snamed = @basics.list_mk_icomb("sl_triple_g", @list.List(sa))
  let safe_renamed = @kernel.eq_mp(@equal.alpha_rule(@kernel.concl(safe), snamed), safe)
  let ta = parts(@kernel.concl(total))
  ta[5] = target_pre
  let named = @basics.list_mk_icomb("sl_total_g", @list.List(ta))
  let renamed = @kernel.eq_mp(@equal.alpha_rule(@kernel.concl(total), named), total)
  { safe: safe_renamed, term: sd_total_piece(renamed).term }
}

///|
fn sd_fr_st(locals_ : Array[String], fact : String) -> String {
  let regs = sd_fr_params + locals_
  let mem = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "((\{sd_fr_guard}) && (\{fact})) && (\{sd_fr_mem("(root1 : \{bs})")})(gs,ms,h)"
  "st(NIL,\{values(regs)},\{mem})"
}

///|
fn Piece::strengthen_pre_under(
  self : Piece,
  pre : @kernel.Term,
  cond : @kernel.Term,
) -> Piece raise {
  let a = parts(@kernel.concl(self.safe))
  let trivial = @basics.aconv(cond, tm("true"))
  let ent_base = @basics.list_mk_icomb("sd_entails", @list.List([pre, a[5]]))
  let ent_goal = if trivial { ent_base } else { @bool.mk_imp(cond, ent_base) }
  let ent_tac = seq([
    rw([thm("sd_entails"), thm("st")]),
    @tactics.conv_tac(sd_beta()),
    if trivial { @tactics.all_tac } else { @tactics.disch_tac },
    gen,
    @tactics.first(
      @list.List([
        @logic.solve(
          @tactics.disch_then(t => {
            let fs = sd_flat(t)
            seq([
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List(
                  fs.map(u => @tactics.accept_tac(u)) +
                  [@tactics.first_assum(u => @tactics.accept_tac(u))],
                ),
              ),
            ])
          }),
        ),
        seq([
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          @tactics.first(
            @list.List([
              @logic.solve(arw([])),
              seq([@logic.subst_vars(), arw([])]),
            ]),
          ),
        ]),
      ]),
    ),
  ])
  let ent_imp = @tactics.prove(ent_goal, ent_tac)
  let ent_raw = if trivial {
    ent_imp
  } else {
    @bool.undisch(ent_imp)
  }
  let ent = @simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(ent_raw)
  let safe_rule = @bool.ispecl(
    @list.List(a[:6].to_owned() + [pre] + a[6:9].to_owned()),
    thm("sl_pre_g"),
  )
  let safe = @bool.mp(safe_rule, @bool.conj(ent, self.safe))
  let ta = parts(@kernel.concl(self.term))
  let ent_t = if @basics.aconv(a[5], ta[3]) {
    ent
  } else {
    let tb = @basics.list_mk_icomb("sd_entails", @list.List([pre, ta[3]]))
    let tg = if trivial { tb } else { @bool.mk_imp(cond, tb) }
    let ti = @tactics.prove(tg, ent_tac)
    @simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(
      if trivial { ti } else { @bool.undisch(ti) },
    )
  }
  let term_rule = @bool.ispecl(
    @list.List(ta[:3].to_owned() + [ta[3], pre, ta[4], ta[5]]),
    thm("sl_term_pre"),
  )
  let term = @bool.mp(term_rule, @bool.conj(ent_t, self.term))
  { safe, term }
}

///|
fn sd_fr_branch(
  op : @kernel.Term,
  c : String,
  yes : Piece,
  no : Piece,
  shared : @kernel.Term,
) -> Piece raise {
  let test_ = word(c)
  let pos = tm("!(\{test_} == word(0))")
  let neg = tm("\{test_} == word(0)")
  let op_args = parts(op)
  let ty = @kernel.rand(op_args[0])
  let y = yes.strengthen_pre_under(shared, pos).block(ty)
  let n = no.strengthen_pre_under(shared, neg).block(ty)
  let a = parts(@kernel.concl(y.safe))
  let args = a[:5].to_owned() +
    parts(a[5]) +
    [tm(test_)] +
    op_args +
    [a[7], a[8]]
  let cond = @bool.ispecl(@list.List(args), thm("sl_if_st_g"))
  let safe = @bool.mp(
    cond,
    @bool.conj(@bool.disch(pos, y.safe), @bool.disch(neg, n.safe)),
  )
  let term = @logic.if_term(@bool.disch(pos, y.term), @bool.disch(neg, n.term))
  let reduce = @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))
  { safe: normal(reduce(safe)), term: normal(reduce(term)) }
}

///|
fn sd_fast_root_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let w = @words.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let root = "(root : \{bs})"
  let lens = "(lens : \{sd_ns})"
  let rb = "(rbits : Num)"
  let idx = "(idx : Num)"
  let ent = "le_bits(\{root},16*\{idx},16)"
  def(
    "sd_root_valid",
    "sd_root_valid(\{root},\{lens},\{rb}) == (" +
    "LENGTH(root) == 2*EXP(2,rbits) && " +
    "(∀ idx : Num, idx < EXP(2,rbits) → \{ent} == 0 || (" +
    "1 <= MOD(\{ent},16) && MOD(\{ent},16) <= rbits && DIV(\{ent},16) < LENGTH(lens) && " +
    "(∀ c : \{bs}, ∀ p : Num, p+rbits <= 8*LENGTH(c) && le_bits(c,p,rbits) == idx → " +
    "decode_symbol(c,p,lens,15) == (DIV(\{ent},16),p+MOD(\{ent},16))))))",
    doc="Soundness invariant for an rbits-wide LSB-first Huffman root lookup table: every nonzero u16 entry (sym << 4) | d predicts decode_symbol at depth 15.",
  )
  // word_or(word_shl(y, k), x) == word_add(word_shl(y, k), x) for k in {1, 4}
  for (k, bound, mask_v) in [(1, 2, 1), (4, 16, 15)] {
    let mask = @equal.conv_rule(
      @calc_num.num_reduce_conv,
      @bool.ispec(
        tm("\{k}"),
        @bool.ispec(
          tm("(x : Word[32])"),
          @bool.conjunct1(w("WORD_AND_MASK_WORD")),
        ),
      ),
    )
    let disjoint = @words.bitblast_rule(
      tm(
        "word_and(word_shl((y : Word[32]),\{k}),word_and((x : Word[32]),word(\{mask_v}))) == word(0)",
      ),
    )
    let _ = lemma(
      "sd_or_shl_add_\{k}",
      "∀ y : Word[32], ∀ x : Word[32], val(x) < \{bound} → word_or(word_shl(y,\{k}),x) == word_add(word_shl(y,\{k}),x)",
      seq([
        strip,
        @logic.have(
          "word_and((x : Word[32]),word(\{mask_v})) == x",
          seq([
            rw([@bool.gen_all(mask)]),
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([tm("val((x : Word[32]))"), tm("\{bound}")]),
                a("MOD_LT"),
              ),
            ),
            @tactics.ants_tac,
            @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
            @tactics.disch_then(t => rw([t, w("WORD_VAL")])),
          ]),
        ),
        @tactics.mp_tac(
          @bool.ispecl(
            @list.List([
              tm("word_shl((y : Word[32]),\{k})"),
              tm("(x : Word[32])"),
            ]),
            w("WORD_ADD_OR"),
          ),
        ),
        @tactics.undisch_then(
          tm("word_and((x : Word[32]),word(\{mask_v})) == x"),
          t => {
            let d = @simp.rewrite_rule(ths([t]))(disjoint)
            rw([d])
          },
        ),
        @tactics.disch_then(t => rw([t])),
      ]),
    )
  }
  let _ = lemma(
    "sd_stream_bit_zero",
    "∀ m : Num, ∀ b : Num, b < 8*m → stream_bit(REPLICATE(m,(word(0) : Word[8])),b) == 0",
    seq([
      strip,
      @logic.have(
        "DIV((b : Num),8) < (m : Num)",
        seq([
          @tactics.mp_tac(
            @bool.ispecl(@list.List([tm("(b : Num)"), tm("8")]), a("DIVISION")),
          ),
          @int.asm_arith_tac,
        ]),
      ),
      rw([thm("stream_bit")]),
      @simp.asm_simp_tac(ths([thm("sd_el_fill"), w("VAL_WORD_0"), a("DIV_0"), a("MOD_0")])),
    ]),
  )
  let _ = lemma(
    "sd_le_bits_zero",
    "∀ k : Num, ∀ m : Num, ∀ b : Num, b+k <= 8*m → le_bits(REPLICATE(m,(word(0) : Word[8])),b,k) == 0",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("le_bits")]),
        seq([
          strip,
          rw([thm("le_bits")]),
          sd_fact("sd_stream_bit_zero", ["(m : Num)", "(b : Num)"], @int.asm_arith_tac),
          @tactics.first_x_assum(ih => {
            @tactics.mp_tac(@bool.ispecl(@list.List([tm("(m : Num)"), tm("(b : Num)+1")]), ih))
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
          ),
          arw([a("MULT_CLAUSES"), a("ADD_CLAUSES")]),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_root_zero",
    "∀ lens : \{sd_ns}, ∀ rbits : Num, sd_root_valid(REPLICATE(2*EXP(2,rbits),(word(0) : Word[8])),lens,rbits)",
    seq([
      rw([thm("sd_root_valid"), l("LENGTH_REPLICATE")]),
      strip,
      @tactics.disj1_tac,
      @tactics.match_mp_tac(thm("sd_le_bits_zero")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_le_bits_mod",
    "∀ c : \{bs}, ∀ p : Num, ∀ d : Num, ∀ rbits : Num, d <= rbits → " +
    "MOD(le_bits(c,p,rbits),EXP(2,d)) == le_bits(c,p,d)",
    seq([
      strip,
      sd_fact("sd_le_cut", ["(c : \{bs})", "(p : Num)", rb, "(d : Num)"], arw([])),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_fast_code_space",
    "∀ lens : \{sd_ns}, ∀ d : Num, ∀ k : Num, " +
    "sd_alphabet(lens,15) && 1 <= d && d <= 15 && k < count(lens,d) → " +
    "first(lens,d)+k < EXP(2,d)",
    seq([
      rw([thm("sd_alphabet")]),
      @tactics.thenl(
        strip,
        @list.List([
          seq([
            @tactics.undisch_tac(tm("tree_complete(\{lens},15)")),
            rw([thm("tree_complete")]),
            strip,
            @logic.have("(d : Num)+(15-d) == 15", @int.asm_arith_tac),
            @logic.have(
              "code_space(\{lens},(d : Num)+(15-d)) <= EXP(2,d+(15-d))",
              arw([a("LE_REFL")]),
            ),
            @tactics.mp_tac(
              at("dynamic_kraft_prefix", [
                "15-(d : Num)",
                lens,
                "(d : Num)",
              ]),
            ),
            arw([thm("code_space")]),
            @int.asm_arith_tac,
          ]),
          seq([
            @tactics.undisch_tac(tm("tree_singleton(\{lens})")),
            rw([thm("tree_singleton")]),
            strip,
            @tactics.thenl(
              @class.asm_cases_tac(tm("(d : Num) == 1")),
              @list.List([
                seq([
                  @logic.have(
                    "first(\{lens},1) == 0 && EXP(2,1) == 2",
                    seq([
                      rw([
                        arith("1 == SUC(0)"),
                        thm("first"),
                        thm("count"),
                        a("EXP"),
                        a("ADD_CLAUSES"),
                        a("MULT_CLAUSES"),
                      ]),
                      calc,
                    ]),
                  ),
                  @tactics.undisch_tac(
                    tm("(k : Num) < count(\{lens},(d : Num))"),
                  ),
                  arw([]),
                  @int.asm_arith_tac,
                ]),
                seq([
                  @logic.have(
                    "count(\{lens},(d : Num)) == 0",
                    seq([
                      rw([thm("count")]),
                      @logic.have("!((d : Num) == 0)", @int.asm_arith_tac),
                      arw([l("LENGTH_EQ_NIL")]),
                      @tactics.undisch_tac(
                        tm("ALL((x : Num) => x <= 1,\{lens})"),
                      ),
                      @tactics.spec_tac(tm(lens), tm(lens)),
                      @lists.list_induct_tac,
                      rw([l("ALL"), l("FILTER")]),
                      strip,
                      @logic.have(
                        "!((h : Num) == (d : Num))",
                        @int.asm_arith_tac,
                      ),
                      @simp.asm_simp_tac(ths([])),
                    ]),
                  ),
                  @int.asm_arith_tac,
                ]),
              ]),
            ),
          ]),
          seq([
            @logic.have(
              "count(\{lens},(d : Num)) == 0",
              seq([
                rw([thm("count")]),
                @logic.have("!((d : Num) == 0)", @int.asm_arith_tac),
                arw([l("LENGTH_EQ_NIL")]),
                @tactics.undisch_tac(tm("ALL((x : Num) => x == 0,\{lens})")),
                @tactics.spec_tac(tm(lens), tm(lens)),
                @lists.list_induct_tac,
                rw([l("ALL"), l("FILTER")]),
                strip,
                @logic.have("!((h : Num) == (d : Num))", @int.asm_arith_tac),
                @simp.asm_simp_tac(ths([])),
              ]),
            ),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_rev_step",
    "∀ b : Num, ∀ rev : Num, ∀ code : Num, ∀ target : Num, " +
    "0 < b && rev*EXP(2,b)+reverse_bits(b,code) == target → " +
    "(2*rev+MOD(code,2))*EXP(2,b-1)+reverse_bits(b-1,DIV(code,2)) == target",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([arith("!(0 < 0)")]),
        seq([
          rw([a("SUC_SUB1"), thm("reverse_bits"), a("EXP")]),
          strip,
          @tactics.pop_assum(t => @tactics.mp_tac(t)),
          rw([a("RIGHT_ADD_DISTRIB"), a("MULT_ASSOC")]),
          @logic.have(
            "EXP(2,(n : Num))*MOD((code : Num),2) == MOD(code,2)*EXP(2,n)",
            rw([a("MULT_SYM")]),
          ),
          @logic.have(
            "((rev : Num)*2)*EXP(2,(n : Num)) == (2*rev)*EXP(2,n)",
            rw([a("MULT_SYM")]),
          ),
          arw([]),
          @int.arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_root_write",
    "∀ root : \{bs}, ∀ lens : \{sd_ns}, ∀ rbits : Num, ∀ d : Num, ∀ k : Num, ∀ j : Num, " +
    "sd_root_valid(root,lens,rbits) && sd_alphabet(lens,15) && " +
    "1 <= d && d <= rbits && rbits <= 9 && k < count(lens,d) && LENGTH(lens) <= 288 && " +
    "j < EXP(2,rbits) && MOD(j,EXP(2,d)) == reverse_bits(d,first(lens,d)+k) → " +
    "sd_root_valid(sd_write16(root,2*j,word(16*symbol_at(lens,d,k,0)+d)),lens,rbits)",
    seq([
      strip,
      @tactics.assume_tac(
        @simp.pure_once_rewrite_rule(ths([thm("sd_root_valid")]))(
          @kernel.assume_rule(tm("sd_root_valid(\{root},\{lens},\{rb})")),
        ),
      ),
      @logic.split_conjs(),
      sd_fact(
        "sd_symbol_bound",
        [lens, "(d : Num)", "(k : Num)", "0"],
        @int.asm_arith_tac,
      ),
      sd_fact(
        "sd_fast_code_space",
        [lens, "(d : Num)", "(k : Num)"],
        @int.asm_arith_tac,
      ),
      @logic.have(
        "16*symbol_at(\{lens},(d : Num),(k : Num),0)+d < 65536",
        @int.asm_arith_tac,
      ),
      @logic.have(
        "val((word(16*symbol_at(\{lens},(d : Num),(k : Num),0)+d) : Word[32])) == 16*symbol_at(lens,d,k,0)+d",
        seq([
          rw([w("VAL_WORD"), w("DIMINDEX_32")]),
          calc,
          @tactics.match_mp_tac(a("MOD_LT")),
          @int.asm_arith_tac,
        ]),
      ),
      sd_fact(
        "sd_write16_view",
        [
          root,
          "2*(j : Num)",
          "(word(16*symbol_at(\{lens},(d : Num),(k : Num),0)+d) : Word[32])",
        ],
        @int.asm_arith_tac,
      ),
      rw([thm("sd_root_valid")]),
      arw([]),
      gen,
      @tactics.disch_tac,
      @tactics.thenl(
        @class.asm_cases_tac(tm("(idx : Num) == (j : Num)")),
        @list.List([
          seq([
            @tactics.disj2_tac,
            @logic.have("16*(j : Num) == 8*(2*j)", @int.arith_tac),
            arw([]),
            @logic.have(
              "DIV(16*symbol_at(\{lens},(d : Num),(k : Num),0)+d,16) == symbol_at(lens,d,k,0) && " +
              "MOD(16*symbol_at(lens,d,k,0)+d,16) == d",
              seq([
                @tactics.match_mp_tac(a("DIVMOD_UNIQ")),
                @int.asm_arith_tac,
              ]),
            ),
            arw([a("ADD_CLAUSES")]),
            @tactics.thenl(
              @tactics.repeat_tac(@tactics.conj_tac),
              @list.List([
                @int.asm_arith_tac,
                seq([
                  strip,
                  @logic.have(
                    "SUC((d : Num)-1) == d && d+(15-d) == 15 && (first(\{lens},d)+(k : Num))-first(lens,d) == k",
                    @int.asm_arith_tac,
                  ),
                  @logic.split_conjs(),
                  @tactics.mp_tac(
                    at("canonical_code_inverse", [
                      "(d : Num)-1",
                      "(c : \{bs})",
                      "(p : Num)",
                      lens,
                      "15-(d : Num)",
                      "first(\{lens},(d : Num))+(k : Num)",
                    ]),
                  ),
                  sd_fact(
                    "sd_le_bits_mod",
                    ["(c : \{bs})", "(p : Num)", "(d : Num)", rb],
                    @int.asm_arith_tac,
                  ),
                  @logic.have(
                    "le_bits((c : \{bs}),(p : Num),(d : Num)) == reverse_bits(d,first(\{lens},d)+(k : Num))",
                    seq([
                      @tactics.undisch_tac(
                        tm(
                          "MOD(le_bits((c : \{bs}),(p : Num),\{rb}),EXP(2,(d : Num))) == le_bits(c,p,d)",
                        ),
                      ),
                      arw([]),
                      @tactics.disch_then(t => @tactics.accept_tac(@equal.sym(t))),
                    ]),
                  ),
                  @logic.have(
                    "in_bits((c : \{bs}),(p : Num),(d : Num))",
                    seq([rw([thm("in_bits")]), @int.asm_arith_tac]),
                  ),
                  @logic.have(
                    "first(\{lens},(d : Num)) <= first(lens,d)+(k : Num) && first(lens,d)+k < first(lens,d)+count(lens,d)",
                    @int.asm_arith_tac,
                  ),
                  @logic.split_conjs(),
                  arw([]),
                  @tactics.disch_then(t => @tactics.accept_tac(t)),
                ]),
              ]),
            ),
          ]),
          seq([
            @logic.have(
              "le_bits(sd_write16(\{root},2*(j : Num),(word(16*symbol_at(\{lens},(d : Num),(k : Num),0)+d) : Word[32])),16*(idx : Num),16) == le_bits(root,16*idx,16)",
              seq([
                @logic.have("16*(idx : Num) == 8*(2*idx)", @int.arith_tac),
                arw([]),
                @tactics.match_mp_tac(thm("sd_write16_other16")),
                @int.asm_arith_tac,
              ]),
            ),
            arw([]),
            @tactics.first_x_assum(t => {
              guard @basics.is_forall(@kernel.concl(t)) else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(@bool.spec(tm(idx), t))
            }),
            arw([]),
            @tactics.disch_then(t => @tactics.accept_tac(t)),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let load0 = @bool.gen_all(
    @simp.rewrite_rule(
      ths([w("WORD_ADD_0"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
    )(
      at("sd_table_load32", [
        "(v : List[Value])",
        "(l : List[Value])",
        word("p"),
        word("word(0)"),
        "(xs : \{bs})",
        "(al : Num)",
        "0",
        "(fp : \{rty})",
      ]),
    ),
  )
  @logic.record("sd_root_load0", load0)
  let wrap_second = (name : String, base_rule : @kernel.Thm) => {
    let q0 = "(q0 : (\{heap}) -> Bool)"
    let fp2 = "(gs : List[Value]) => (ms : Num) => star(\{q0},(fp : \{rty})(gs,ms))"
    let th0 = @bool.spec_all(base_rule)
    let inst = normal(@kernel.inst_rule(@list.List([(tm(fp2), tm("(fp : \{rty})"))]), th0))
    let swapped = @simp.pure_once_rewrite_rule(ths([thm("star_left_comm")]))(inst)
    @logic.record(name, @bool.gen_all(swapped))
  }
  wrap_second("sd_fr_load0", load0)
  wrap_second("sd_fr_load32", thm("sd_table_load32"))
  wrap_second("sd_fr_load16", thm("sd_table_load16"))
  let _ = lemma(
    "sd_shl1_val",
    "∀ x : Word[32], val(x) <= 15 → val(word_jshl(word(1),x)) == EXP(2,val(x))",
    seq([
      strip,
      @logic.have(
        "EXP(2,val(\{word("x")})) <= EXP(2,15)",
        seq([rw([a("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      calc,
      @tactics.disch_tac,
      sd_fact("val_jshl", [word("word(1)"), word("x")], @int.asm_arith_tac),
      arw([w("VAL_WORD_1"), a("MULT_CLAUSES")]),
      @tactics.match_mp_tac(a("MOD_LT")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_shl_1",
    "∀ x : Word[32], val(x) < 2147483648 → val(word_jshl(x,word(1))) == 2*val(x)",
    seq([
      strip,
      sd_fact("val_jshl", [word("x"), word("word(1)")], seq([rw([w("VAL_WORD_1")]), @int.arith_tac])),
      arw([w("VAL_WORD_1")]),
      calc,
      @logic.have("val(\{word("x")})*2 == 2*val(x)", @int.arith_tac),
      arw([]),
      @tactics.match_mp_tac(a("MOD_LT")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_shl_2",
    "∀ x : Word[32], val(x) < 1073741824 → val(word_jshl(x,word(2))) == 4*val(x)",
    seq([
      strip,
      sd_fact("val_jshl", [word("x"), word("word(2)")], seq([rw([w("VAL_WORD"), w("DIMINDEX_32")]), calc, @int.arith_tac])),
      arw([w("VAL_WORD"), w("DIMINDEX_32")]),
      calc,
      @logic.have("val(\{word("x")})*4 == 4*val(x)", @int.arith_tac),
      arw([]),
      @tactics.match_mp_tac(a("MOD_LT")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_pack_ent",
    "∀ s : Num, ∀ d : Num, s < 288 && d <= 15 → " +
    "word_or(word_jshl(word(s),word(4)),word(d)) == (word(16*s+d) : Word[32])",
    seq([
      strip,
      @logic.have(
        "(s : Num) < 4294967296 && (d : Num) < 16 && 16*s+d < 4294967296",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @logic.have(
        "word_shl((word((s : Num)) : Word[32]),4) == word_jshl(word(s),word(4))",
        seq([rw([w("word_jshl"), w("VAL_WORD"), w("DIMINDEX_32")]), calc]),
      ),
      @tactics.mp_tac(
        at("sd_or_shl_add_4", [
          "(word((s : Num)) : Word[32])",
          "(word((d : Num)) : Word[32])",
        ]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            rw([w("VAL_WORD"), w("DIMINDEX_32")]),
            calc,
            @simp.asm_simp_tac(ths([a("MOD_LT")])),
            @int.asm_arith_tac,
          ]),
          @tactics.disch_then(t => @tactics.assume_tac(t)),
        ]),
      ),
      rw([@equal.gsym(w("VAL_EQ"))]),
      @tactics.undisch_then(
        tm("word_shl((word((s : Num)) : Word[32]),4) == word_jshl(word(s),word(4))"),
        t => rw([@equal.sym(t)]),
      ),
      arw([w("VAL_WORD_ADD"), w("VAL_WORD_SHL"), w("VAL_WORD"), w("DIMINDEX_32")]),
      calc,
      @logic.have("MOD((s : Num),4294967296) == s", seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac])),
      @logic.have("MOD((d : Num),4294967296) == d", seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac])),
      @logic.have("MOD(16*(s : Num),4294967296) == 16*s", seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac])),
      arw([]),
      @tactics.refl_tac,
    ]),
  )
  let _ = lemma(
    "sd_rev_word_step",
    "∀ rev : Word[32], ∀ code : Word[32], val(rev) < 1024 → " +
    "val(word_or(word_and(code,word(1)),word_jshl(rev,word(1)))) == 2*val(rev)+MOD(val(code),2) && " +
    "val(word_jushr(code,word(1))) == DIV(val(code),2)",
    seq([
      strip,
      @logic.have(
        "val(word_and(\{word("code")},word(1))) == MOD(val(code),2) && MOD(val(code),2) < 2",
        seq([
          @tactics.mp_tac(
            @equal.conv_rule(@calc_num.num_reduce_conv, at("val_low_mask", [word("code"), "1"])),
          ),
          @tactics.mp_tac(
            @bool.ispecl(
              @list.List([tm("val(\{word("code")})"), tm("2")]),
              a("DIVISION"),
            ),
          ),
          @int.arith_tac,
        ]),
      ),
      @logic.split_conjs(),
      @logic.have(
        "word_or(word_and(\{word("code")},word(1)),word_jshl(\{word("rev")},word(1))) == " +
        "word_add(word_jshl(rev,word(1)),word_and(code,word(1)))",
        seq([
          @simp.once_rewrite_tac(
            ths([
              @words.bitblast_rule(
                tm("word_or((a : Word[32]),(b : Word[32])) == word_or(b,a)"),
              ),
            ]),
          ),
          rw([w("word_jshl"), w("VAL_WORD_1"), w("DIMINDEX_32")]),
          calc,
          @tactics.match_mp_tac(thm("sd_or_shl_add_1")),
          arw([]),
        ]),
      ),
      sd_fact("val_jshl", [word("rev"), word("word(1)")], seq([rw([w("VAL_WORD_1")]), @int.arith_tac])),
      sd_fact("val_jushr", [word("code"), word("word(1)")], seq([rw([w("VAL_WORD_1")]), @int.arith_tac])),
      arw([w("VAL_WORD_ADD"), w("VAL_WORD_1"), w("DIMINDEX_32")]),
      calc,
      @logic.have("MOD(2*val(\{word("rev")}),4294967296) == 2*val(rev)", seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac])),
      arw([]),
      @tactics.match_mp_tac(a("MOD_LT")),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_fr_goal_with(
  base : @kernel.Term,
  extra_vars : Array[String],
  back : String,
  rank_name : String,
) -> @kernel.Term raise {
  let (vars, triple) = @basics.strip_forall(base)
  let labels = @basics.list_mk_icomb(
    "CONS",
    @list.List([tm(back), parts(triple)[8]]),
  )
  @bool.list_mk_forall(
    @list.List(vars.to_array() + extra_vars.map(v => tm("(\{v})")) + [tm("(\{rank_name} : Num)")]),
    @kernel.mk_comb(@kernel.rator(triple), labels),
  )
}

///|
fn sd_fr_view(
  locals_ : Array[String],
  fact : String,
  stack~ : Array[String] = [],
  root_var~ : String = "root1",
) -> String {
  let regs = sd_fr_params + locals_
  let mem = sd_fr_mem("(\{root_var} : \{bs})")
  "\{state_lambda}((\{sd_fr_guard}) && (\{fact})) && st(\{values(stack)},\{values(regs)},\{mem})(vs,lc,gs,ms,h)"
}

///|
fn sd_fr_ex(
  vars : Array[String],
  locals_ : Array[String],
  fact : String,
) -> String {
  let regs = sd_fr_params + locals_
  let mem = sd_fr_mem("(root1 : \{bs})")
  let qs = vars.map(v => "∃ \{v}, ").join("")
  "\{state_lambda}\{qs}((\{sd_fr_guard}) && (\{fact})) && st(NIL,\{values(regs)},\{mem})(vs,lc,gs,ms,h)"
}

///|
fn sd_fast_root_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let ins = ops(f)
  let depth_loop = ins[23]
  assert_eq(@logic.head_name(depth_loop), "Loop")
  let depth_body = @basics.dest_list(@kernel.rand(depth_loop)).to_array()
  let depth_if = depth_body[4]
  let depth_then = sd_arms(depth_if, 1)
  let k_loop = depth_then[20]
  assert_eq(@logic.head_name(k_loop), "Loop")
  let k_body = @basics.dest_list(@kernel.rand(k_loop)).to_array()
  let k_if = k_body[4]
  let k_then = sd_arms(k_if, 1)
  let rev_loop = k_then[21]
  let fill_loop = k_then[22]
  assert_eq(@logic.head_name(rev_loop), "Loop")
  assert_eq(@logic.head_name(fill_loop), "Loop")
  let rsize = "word(EXP(2,val(\{word("rbits")})))"
  let root_ptr = sd_fr_root_addr
  let tab_ptr = sd_fr_tab_addr
  let fr_rws = [
    thm("sd_shl1_val"),
    thm("sd_shl_1"),
    thm("sd_shl_2"),
    thm("sd_pack_ent"),
    thm("sd_rev_word_step"),
    thm("wasm_bool_zero"),
    thm("val_add_nowrap"),
    thm("val_sub_nowrap"),
    @words.thm("WORD_VAL"),
    @words.thm("VAL_WORD_0"),
    @arith.thm("ADD_CLAUSES"),
    @arith.thm("MULT_CLAUSES"),
  ]
  let fr_rules = [
    "sd_fr_load0", "sd_fr_load32", "sd_fr_load16", "sd_table_store16",
    "st_memory_fill",
  ]
  let state_vars = [
    "root1 : " + bs,
    "d : Word[32]",
    "k : Word[32]",
    "rev : Word[32]",
    "maxd : Word[32]",
    "code : Word[32]",
    "idx : Word[32]",
    "b : Word[32]",
    "cnt : Word[32]",
    "fc : Word[32]",
    "off : Word[32]",
    "stride : Word[32]",
    "ent : Word[32]",
  ]
  let state_terms = [
    "(root1 : \{bs})",
    word("d"),
    word("k"),
    word("rev"),
    word("maxd"),
    word("code"),
    word("idx"),
    word("b"),
    word("cnt"),
    word("fc"),
    word("off"),
    word("stride"),
    word("ent"),
  ]
  let locs = [
    "d", "k", "rev", "maxd", "code", tab_ptr, "idx", "b", root_ptr, rsize,
    "cnt", "fc", "off", "stride", "ent",
  ]
  let depth_fact = "1 <= val(d) && val(d) <= val(maxd)+1 && val(maxd) <= val(rbits) && sd_root_valid(root1,lens,val(rbits))"
  let depth_back = sd_fr_ex(
    state_vars,
    locs,
    "\{depth_fact} && val(maxd)+1-val(d) < (drank : Num)",
  )
  let depth_exit = sd_fr_ex(state_vars, locs, depth_fact)
  let init_post = sd_fr_ex(state_vars, locs, "\{depth_fact} && val(d) == 1")
  let clamped = "if word_ugt(word(sd_at((rows : \{bs}),0)),\{word("rbits")}) { rbits } else { word(sd_at(rows,0)) }"
  let zero_root = "REPLICATE(2*EXP(2,val(\{word("rbits")})),(word(0) : Word[8]))"
  let after_if_locs = [
    "word(0)", "word(0)", "word(0)", clamped, "word(0)", tab_ptr, "word(0)",
    "word(0)", root_ptr, rsize, "word(0)", "word(0)", "word(0)", "word(0)",
    "word(0)",
  ]
  let after_if = "st(NIL,\{values(sd_fr_params + after_if_locs)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{sd_fr_guard}) && (\{sd_fr_mem(zero_root)})(gs,ms,h))"
  let fr_init_prep = seq([
    @logic.have(
      "EXP(2,val(\{word("rbits")})) <= EXP(2,9) && 0 < EXP(2,val(rbits))",
      seq([
        rw([@arith.thm("LE_EXP")]),
        @tactics.mp_tac(
          @bool.ispecl(
            @list.List([tm("2"), tm("val(\{word("rbits")})")]),
            @arith.thm("EXP_EQ_0"),
          ),
        ),
        @int.asm_arith_tac,
      ]),
    ),
    @tactics.pop_assum(t => @tactics.mp_tac(t)),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    sd_fact("sd_shl1_val", [word("rbits")], @int.asm_arith_tac),
    sd_fact(
      "sd_shl_1",
      ["word_jshl(word(1),\{word("rbits")})"],
      @int.asm_arith_tac,
    ),
  ])
  let fr_init_if_arm = seq([
    fr_init_prep,
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        seq([
          rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          arw([]),
          @tactics.conv_tac(@equal.sym_conv),
          @tactics.match_mp_tac(@arith.thm("MOD_LT")),
          @int.asm_arith_tac,
        ]),
        seq([
          @tactics.first_x_assum(t => {
            guard @logic.head_name(@kernel.concl(t)) == "star" else { return @tactics.no_tac }
            @tactics.mp_tac(t)
          }),
          arw([@words.thm("WORD_ZX_0")]),
          @tactics.disch_then(t => @tactics.accept_tac(t)),
        ]),
      ]),
    ),
  ])
  let pre_fill = scalar_piece(
    "fr_init",
    body,
    a[5],
    ins[:23].to_owned(),
    tm(init_post),
    afters=[after_if],
    extra_rules=fr_rules,
    rws=fr_rws,
    vcs=[
      seq([
        fr_init_prep,
        sd_fact("val_add_nowrap", [word("p"), word("roff")], @int.asm_arith_tac),
        @int.asm_arith_tac,
      ]),
      seq([
        sd_fact("val_add_nowrap", [word("p"), word("toff")], @int.asm_arith_tac),
        @int.asm_arith_tac,
      ]),
      fr_init_if_arm,
      fr_init_if_arm,
      seq([
        @tactics.exists_tac(tm(zero_root)),
        rw([@words.thm("VAL_WORD_1"), thm("sd_root_zero")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(
              seq([
                rw([thm("val_ugt")]),
                @class.cond_cases_tac,
                @int.asm_arith_tac,
              ]),
            ),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
    ],
  )
  // Build depth body with explicit state_vars in ∀, then hide_vars + ranked.
  let depth_ctx = sd_fr_goal_with(body, state_vars, depth_back, "drank")
  let depth_in_if = sd_with_lab(depth_ctx, tm(depth_exit))
  let k_base = "1 <= val(d) && val(d) <= val(maxd) && val(maxd) <= val(rbits) && " +
    "val(maxd)+1-val(d) == (drank : Num) && " +
    "val(cnt) == count(lens,val(d)) && val(fc) == first(lens,val(d)) && " +
    "val(off) == sd_rank_start(lens,val(d)) && val(stride) == EXP(2,val(d)) && " +
    "val(k) <= val(cnt) && sd_root_valid(root1,lens,val(rbits))"
  let k_back = sd_fr_ex(
    state_vars,
    locs,
    "\{k_base} && val(cnt)-val(k) < (krank : Num)",
  )
  let k_exit = sd_fr_ex(state_vars, locs, "\{k_base} && val(k) == val(cnt)")
  let k_enter = sd_fr_ex(state_vars, locs, "\{k_base} && val(k) == 0")
  let k_ctx = sd_fr_goal_with(depth_in_if, [], k_back, "krank")
  let k_in_if = sd_with_lab(k_ctx, tm(k_exit))
  // Inner loops rev_loop and fill_loop inside k_in_if
  let sym_val = "symbol_at((lens : \{sd_ns}),val(\{word("d")}),val(\{word("k")}),0)"
  let target_rev = "reverse_bits(val(\{word("d")}),first((lens : \{sd_ns}),val(d))+val(\{word("k")}))"
  let rev_base = "\{k_base} && val(cnt)-val(k) == (krank : Num) && val(k) < val(cnt) && " +
    "val(ent) == 16*\{sym_val}+val(d)"
  let rev_inv_fact = "\{rev_base} && 1 <= val(b) && val(b) <= val(d) && val(rev) < EXP(2,val(d)-val(b)) && " +
    "val(rev)*EXP(2,val(b))+reverse_bits(val(b),val(code)) == \{target_rev}"
  let rev_back = sd_fr_ex(
    state_vars,
    locs,
    "\{rev_inv_fact} && val(b)-1 < (brank : Num)",
  )
  let rev_done = sd_fr_ex(
    state_vars,
    locs,
    "\{rev_base} && val(rev) == \{target_rev} && val(rev) < EXP(2,val(d))",
  )
  let rev_enter = sd_fr_ex(
    state_vars,
    locs,
    "\{rev_base} && val(b) == val(d) && val(rev) == 0 && val(code) == first(lens,val(d))+val(k)",
  )
  let rev_ctx = sd_fr_goal_with(k_in_if, [], rev_back, "brank")
  let rev_raw = scalar_piece(
    "fr_rev_body",
    rev_ctx,
    tm(sd_fr_view(locs, "\{rev_inv_fact} && val(b)-1 == (brank : Num)")),
    @basics.dest_list(@kernel.rand(rev_loop)).to_array(),
    tm(rev_done),
    rws=fr_rws,
    vcs=[
      // VC 1: br_if 0 back-edge (!(word_sub(b, word(1)) == word(0)))
      seq([
        @logic.have(
          "EXP(2,val(\{word("d")})-val(\{word("b")})) <= EXP(2,9)",
          seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
        ),
        @tactics.pop_assum(t => @tactics.mp_tac(t)),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @tactics.disch_tac,
        sd_fact("val_sub_nowrap", [word("b"), word("word(1)")], seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac])),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("VAL_WORD_1")]))),
        @logic.have(
          "!(val(\{word("b")})-1 == 0)",
          seq([
            @tactics.undisch_tac(tm("!(word_sub(\{word("b")},word(1)) == word(0))")),
            rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        sd_fact("sd_rev_word_step", [word("rev"), word("code")], @int.asm_arith_tac),
        sd_fact(
          "sd_rev_step",
          ["val(\{word("b")})", "val(\{word("rev")})", "val(\{word("code")})", target_rev],
          @int.asm_arith_tac,
        ),
        sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              @tactics.exists_tac(tm("(root1 : \{bs})")),
              @logic.have(
                "val(\{word("d")})-(brank : Num) == SUC(val(d)-val(\{word("b")}))",
                @int.asm_arith_tac,
              ),
              @tactics.mp_tac(
                @bool.ispecl(
                  @list.List([tm("val(\{word("code")})"), tm("2")]),
                  @arith.thm("DIVISION"),
                ),
              ),
              @tactics.disch_tac,
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @logic.solve(@tactics.refl_tac),
                  @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                  @logic.solve(@int.asm_arith_tac),
                  @logic.solve(seq([
                    @tactics.undisch_tac(
                      tm("(2*val(\{word("rev")})+MOD(val(\{word("code")}),2))*EXP(2,val(\{word("b")})-1)+reverse_bits(val(b)-1,DIV(val(code),2)) == \{target_rev}"),
                    ),
                    arw([]),
                  ])),
                  @logic.solve(seq([
                    arw([@arith.thm("EXP"), @arith.thm("MULT_CLAUSES"), @arith.thm("ADD_CLAUSES")]),
                    @int.asm_arith_tac,
                  ])),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
      // VC 2: loop exit (word_sub(b, word(1)) == word(0))
      seq([
        @logic.have(
          "EXP(2,val(\{word("d")})-val(\{word("b")})) <= EXP(2,9)",
          seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
        ),
        @tactics.pop_assum(t => @tactics.mp_tac(t)),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @tactics.disch_tac,
        sd_fact("val_sub_nowrap", [word("b"), word("word(1)")], seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac])),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("VAL_WORD_1")]))),
        @logic.have(
          "val(\{word("b")}) == 1",
          seq([
            @tactics.undisch_tac(tm("word_sub(\{word("b")},word(1)) == word(0)")),
            rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        sd_fact("sd_rev_word_step", [word("rev"), word("code")], @int.asm_arith_tac),
        sd_fact(
          "sd_rev_step",
          ["1", "val(\{word("rev")})", "val(\{word("code")})", target_rev],
          seq([
            @tactics.undisch_tac(
              tm("val(\{word("rev")})*EXP(2,val(\{word("b")}))+reverse_bits(val(b),val(\{word("code")})) == \{target_rev}"),
            ),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(
            ths([
              @arith.thm("SUB_REFL"),
              @arith.thm("EXP"),
              thm("reverse_bits"),
              @arith.thm("MULT_CLAUSES"),
              @arith.thm("ADD_CLAUSES"),
            ]),
          ),
        ),
        @tactics.exists_tac(tm("(root1 : \{bs})")),
        @logic.have("val(\{word("d")}) == SUC(val(d)-1)", @int.asm_arith_tac),
        @tactics.mp_tac(
          @bool.ispecl(
            @list.List([tm("val(\{word("code")})"), tm("2")]),
            @arith.thm("DIVISION"),
          ),
        ),
        @tactics.disch_tac,
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(seq([arw([])])),
            @logic.solve(seq([
              @tactics.undisch_tac(tm("val(\{word("d")}) == SUC(val(d)-1)")),
              @tactics.disch_then(deq => seq([
                @logic.have(
                  "EXP(2,val(\{word("d")})) == 2*EXP(2,val(d)-1)",
                  seq([
                    @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(_ => deq))),
                    rw([@arith.thm("EXP")]),
                  ]),
                ),
                @tactics.undisch_tac(tm("val(\{word("rev")}) < EXP(2,val(\{word("d")})-val(\{word("b")}))")),
                arw([]),
                @int.asm_arith_tac,
              ])),
            ])),
          ]),
        ),
      ]),
    ],
  )
  let rev_rank_tac = seq([
    rw([thm("st")]),
    strip,
    arw([]),
    sd_witness(["val(\{word("b")})-1"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([sd_witness(state_terms), arw([]), @int.asm_arith_tac]),
      ]),
    ),
  ])
  let rev_piece = rev_raw.hide_vars(state_vars).ranked(
    "fr_rev_loop",
    "brank",
    "9",
    rev_enter,
    rev_rank_tac,
    seq([
      rw([thm("st")]),
      strip,
      arw([]),
      sd_witness(["val(\{word("d")})-1"]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @int.asm_arith_tac,
          seq([
            sd_witness(state_terms),
            arw([@arith.thm("SUB_REFL"), @arith.thm("EXP"), @arith.thm("MULT_CLAUSES"), @arith.thm("ADD_CLAUSES")]),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
  // Fill loop
  let fill_inv_fact = "\{rev_base} && val(rev) < EXP(2,val(rbits)) && MOD(val(rev),EXP(2,val(d))) == \{target_rev}"
  let fill_back = sd_fr_ex(
    state_vars,
    locs,
    "\{fill_inv_fact} && EXP(2,val(rbits))-1-val(rev) < (frank : Num)",
  )
  let fill_done = sd_fr_ex(
    state_vars,
    locs,
    "\{k_base} && val(cnt)-val(k) == (krank : Num) && val(k) < val(cnt)",
  )
  let fill_ctx = sd_fr_goal_with(k_in_if, [], fill_back, "frank")
  let fill_prep = seq([
    @logic.have(
      "EXP(2,val(\{word("rbits")})) <= EXP(2,9) && EXP(2,val(\{word("d")})) <= EXP(2,val(rbits)) && 0 < EXP(2,val(d))",
      seq([
        rw([@arith.thm("LE_EXP")]),
        @tactics.mp_tac(
          @bool.ispecl(
            @list.List([tm("2"), tm("val(\{word("d")})")]),
            @arith.thm("EXP_EQ_0"),
          ),
        ),
        @int.asm_arith_tac,
      ]),
    ),
    @tactics.pop_assum(t => @tactics.mp_tac(t)),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    @logic.have(
      "LENGTH((root1 : \{bs})) == 2*EXP(2,val(\{word("rbits")}))",
      seq([
        @tactics.undisch_tac(
          tm("sd_root_valid((root1 : \{bs}),(lens : \{sd_ns}),val(\{word("rbits")}))"),
        ),
        rw([thm("sd_root_valid")]),
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        arw([]),
      ]),
    ),
    sd_fact("sd_shl_1", [word("rev")], @int.asm_arith_tac),
    sd_fact("val_add_nowrap", [word("p"), word("roff")], @int.asm_arith_tac),
  ])
  let fill_write_prep = seq([
    fill_prep,
    sd_fact(
      "sd_root_write",
      [
        "(root1 : \{bs})",
        "(lens : \{sd_ns})",
        "val(\{word("rbits")})",
        "val(\{word("d")})",
        "val(\{word("k")})",
        "val(\{word("rev")})",
      ],
      @int.asm_arith_tac,
    ),
    @logic.have(
      "\{word("ent")} == word(16*\{sym_val}+val(\{word("d")}))",
      seq([
        rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        sd_fact("sd_symbol_bound", ["(lens : \{sd_ns})", "val(\{word("d")})", "val(\{word("k")})", "0"], @int.asm_arith_tac),
        arw([]),
        @tactics.conv_tac(@equal.sym_conv),
        @tactics.match_mp_tac(@arith.thm("MOD_LT")),
        @int.asm_arith_tac,
      ]),
    ),
    @logic.have(
      "sd_root_valid(sd_write16((root1 : \{bs}),2*val(\{word("rev")}),\{word("ent")}),(lens : \{sd_ns}),val(\{word("rbits")}))",
      arw([]),
    ),
  ])
  let fill_raw = scalar_piece(
    "fr_fill_body",
    fill_ctx,
    tm(sd_fr_view(locs, "\{fill_inv_fact} && EXP(2,val(rbits))-1-val(rev) == (frank : Num)")),
    @basics.dest_list(@kernel.rand(fill_loop)).to_array(),
    tm(fill_done),
    extra_rules=fr_rules,
    rws=fr_rws,
    vcs=[
      // VC 1: sd_table_store16 side-condition
      seq([fill_prep, @int.asm_arith_tac]),
      // VC 2: br_if 0 back-edge
      seq([
        fill_write_prep,
        sd_fact("val_add_nowrap", [word("rev"), word("stride")], @int.asm_arith_tac),
        @logic.have(
          "val(word_add(\{word("rev")},\{word("stride")})) < EXP(2,val(\{word("rbits")}))",
          seq([
            @tactics.first_x_assum(t => {
              guard @logic.head_name(@kernel.concl(t)) == "word_ult" else { return @tactics.no_tac }
              @tactics.mp_tac(t)
            }),
            rw([thm("val_ult"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @logic.have("MOD(EXP(2,val(\{word("rbits")})),4294967296) == EXP(2,val(rbits))", seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac])),
            arw([]),
          ]),
        ),
        @logic.have(
          "MOD(val(\{word("rev")})+EXP(2,val(\{word("d")})),EXP(2,val(d))) == MOD(val(rev),EXP(2,val(d)))",
          seq([
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([
                  tm("val(\{word("rev")})"),
                  tm("EXP(2,val(\{word("d")}))"),
                  tm("EXP(2,val(\{word("d")}))"),
                ]),
                @arith.thm("MOD_ADD_MOD"),
              ),
            ),
            rw([@arith.thm("MOD_REFL"), @arith.thm("ADD_CLAUSES"), @arith.thm("MOD_MOD_REFL")]),
            @int.asm_arith_tac,
          ]),
        ),
        sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              @tactics.exists_tac(tm("sd_write16((root1 : \{bs}),2*val(\{word("rev")}),\{word("ent")})")),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @logic.solve(seq([rw([@lists.thm("APPEND")]), @tactics.refl_tac])),
                  @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                  @logic.solve(@int.asm_arith_tac),
                  @logic.solve(seq([arw([])])),
                  @logic.solve(seq([
                    @tactics.first_x_assum(t => {
                      guard @logic.head_name(@kernel.concl(t)) == "star" else { return @tactics.no_tac }
                      @tactics.mp_tac(t)
                    }),
                    arw([@arith.thm("ADD_CLAUSES"), @equal.gsym(thm("sd_write16"))]),
                    @tactics.disch_then(t => @tactics.accept_tac(t)),
                  ])),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
      // VC 3: loop exit
      seq([
        fill_write_prep,
        @tactics.exists_tac(tm("sd_write16((root1 : \{bs}),2*val(\{word("rev")}),\{word("ent")})")),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(seq([
              @tactics.first_x_assum(t => {
                guard @logic.head_name(@kernel.concl(t)) == "star" else { return @tactics.no_tac }
                @tactics.mp_tac(t)
              }),
              arw([@arith.thm("ADD_CLAUSES"), @equal.gsym(thm("sd_write16"))]),
              @tactics.disch_then(t => @tactics.accept_tac(t)),
            ])),
          ]),
        ),
      ]),
    ],
  )
  let fill_rank_tac = seq([
    rw([thm("st")]),
    strip,
    arw([]),
    sd_witness(["EXP(2,val(\{word("rbits")}))-1-val(\{word("rev")})"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([sd_witness(state_terms), arw([]), @int.asm_arith_tac]),
      ]),
    ),
  ])
  let fill_piece = fill_raw.hide_vars(state_vars).ranked(
    "fr_fill_loop",
    "frank",
    "512",
    rev_done,
    fill_rank_tac,
    seq([
      rw([thm("st")]),
      strip,
      arw([]),
      @logic.have(
        "EXP(2,val(\{word("d")})) <= EXP(2,val(\{word("rbits")})) && EXP(2,val(rbits)) <= EXP(2,9)",
        seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      strip,
      @logic.have(
        "MOD(val(\{word("rev")}),EXP(2,val(\{word("d")}))) == val(rev)",
        seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac]),
      ),
      sd_witness(["EXP(2,val(\{word("rbits")}))-1-val(\{word("rev")})"]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @int.asm_arith_tac,
          seq([sd_witness(state_terms), arw([]), @int.asm_arith_tac]),
        ]),
      ),
    ]),
  )
  // k_loop body (explicit state_vars -> branch -> hide_vars -> ranked)
  let k_here = sd_fr_view(locs, "\{k_base} && val(cnt)-val(k) == (krank : Num)")
  let k_test_cond = "wasm_bool(word_uge(\{word("k")},\{word("cnt")}) == false)"
  let k_prep_ctx = seq([
    @logic.have(
      "val(\{word("k")}) < val(\{word("cnt")})",
      seq([
        @tactics.first_x_assum(t => {
          guard @logic.show(@kernel.concl(t)).contains("word_uge") else { return @tactics.no_tac }
          @tactics.mp_tac(t)
        }),
        rw([thm("wasm_bool_zero"), thm("val_uge")]),
        @int.asm_arith_tac,
      ]),
    ),
    @tactics.assume_tac(at("sd_rank_bound", ["(lens : \{sd_ns})", "val(\{word("d")})"])),
    sd_fact("val_add_nowrap", [word("p"), word("toff")], @int.asm_arith_tac),
    sd_fact("val_add_nowrap", [word("k"), word("off")], @int.asm_arith_tac),
    sd_fact("sd_shl_1", ["word_add(\{word("k")},\{word("off")})"], @int.asm_arith_tac),
  ])
  let k_prep = scalar_piece(
    "fr_k_prep",
    k_in_if,
    tm(sd_fr_view(locs, "\{k_base} && val(cnt)-val(k) == (krank : Num) && !(\{k_test_cond} == word(0))")),
    k_then[:21].to_owned(),
    tm(rev_enter),
    extra_rules=fr_rules,
    rws=fr_rws,
    vcs=[
      // VC 1: sd_fr_load16 side-condition
      seq([k_prep_ctx, @int.asm_arith_tac]),
      // VC 2: rev_enter postcondition
      seq([
        k_prep_ctx,
        sd_fact("sd_fast_code_space", ["(lens : \{sd_ns})", "val(\{word("d")})", "val(\{word("k")})"], @int.asm_arith_tac),
        sd_fact("sd_symbol_bound", ["(lens : \{sd_ns})", "val(\{word("d")})", "val(\{word("k")})", "0"], @int.asm_arith_tac),
        @logic.have(
          "EXP(2,val(\{word("d")})) <= EXP(2,9)",
          seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
        ),
        @tactics.pop_assum(t => @tactics.mp_tac(t)),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @tactics.disch_tac,
        @tactics.undisch_tac(tm("sd_canonical((rows : \{bs}),0,(lens : \{sd_ns}),15)")),
        @tactics.disch_then(t => {
          @tactics.strip_assume_tac(
            @simp.rewrite_rule(ths([@arith.thm("ADD_CLAUSES")]))(
              @simp.pure_once_rewrite_rule(ths([thm("sd_canonical")]))(t),
            ),
          )
        }),
        @tactics.first_x_assum(t => {
          guard @basics.is_forall(@kernel.concl(t)) else { return @tactics.no_tac }
          @tactics.mp_tac(@bool.spec(tm("val(\{word("d")})"), t))
        }),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.strip_assume_tac(t))]),
        ),
        @tactics.first_x_assum(t => {
          guard @basics.is_forall(@kernel.concl(t)) else { return @tactics.no_tac }
          @tactics.mp_tac(@bool.spec(tm("val(\{word("k")})"), t))
        }),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
        @logic.have(
          "8*(val(word_jshl(word_add(\{word("k")},\{word("off")}),word(1)))+192) == 8*(192+2*(sd_rank_start((lens : \{sd_ns}),val(\{word("d")}))+val(k)))",
          @int.asm_arith_tac,
        ),
        sd_fact("sd_pack_ent", [sym_val, "val(\{word("d")})"], @int.asm_arith_tac),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("WORD_VAL")]))),
        sd_fact("val_add_nowrap", [word("k"), word("fc")], @int.asm_arith_tac),
        @tactics.exists_tac(tm("(root1 : \{bs})")),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(@int.asm_arith_tac),
            @logic.solve(seq([
              arw([@words.thm("WORD_VAL"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
              @tactics.match_mp_tac(@arith.thm("MOD_LT")),
              @int.asm_arith_tac,
            ])),
          ]),
        ),
      ]),
    ],
  )
  let k_inc = scalar_piece(
    "fr_k_inc",
    k_in_if,
    tm(sd_fr_view(locs, "\{k_base} && val(cnt)-val(k) == (krank : Num) && val(k) < val(cnt)")),
    k_then[23:].to_owned(),
    tm(k_exit),
    rws=fr_rws,
    vcs=[
      seq([
        @tactics.assume_tac(at("sd_rank_bound", ["(lens : \{sd_ns})", "val(\{word("d")})"])),
        sd_fact("val_add_nowrap", [word("k"), word("word(1)")], seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac])),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("VAL_WORD_1")]))),
        sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              @tactics.exists_tac(tm("(root1 : \{bs})")),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                  @logic.solve(seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac])),
                  @logic.solve(@tactics.refl_tac),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
    ],
  ).hide_vars(state_vars)
  let k_yes = k_prep.then_(rev_piece).then_(fill_piece).then_(k_inc)
  let k_no = scalar_piece(
    "fr_k_no",
    k_in_if,
    tm(sd_fr_view(locs, "\{k_base} && val(cnt)-val(k) == (krank : Num) && \{k_test_cond} == word(0)")),
    sd_arms(k_if, 2),
    tm(k_exit),
    rws=fr_rws,
    vcs=[
      seq([
        @logic.have(
          "val(\{word("k")}) == val(\{word("cnt")})",
          seq([
            @tactics.first_x_assum(t => {
              guard @logic.show(@kernel.concl(t)).contains("word_uge") else { return @tactics.no_tac }
              @tactics.mp_tac(t)
            }),
            rw([thm("wasm_bool_zero"), thm("val_uge")]),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.exists_tac(tm("(root1 : \{bs})")),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
    ],
  )
  let k_branch = sd_fr_branch(
    k_if,
    k_test_cond,
    k_yes,
    k_no,
    tm(sd_fr_st(locs, "\{k_base} && val(cnt)-val(k) == (krank : Num)")),
  )
  let k_head = scalar_piece(
    "fr_k_head",
    k_ctx,
    tm(k_here),
    k_body[:4].to_owned(),
    k_branch.entry(),
    rws=fr_rws,
  )
  let k_rank_tac = seq([
    rw([thm("st")]),
    strip,
    arw([]),
    sd_witness(["val(\{word("cnt")})-val(\{word("k")})"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([sd_witness(state_terms), arw([]), @int.asm_arith_tac]),
      ]),
    ),
  ])
  let k_piece = k_head.then_(k_branch).hide_vars(state_vars).ranked(
    "fr_k_loop",
    "krank",
    "288",
    k_enter,
    k_rank_tac,
    seq([
      rw([thm("st")]),
      strip,
      arw([]),
      @tactics.assume_tac(at("sd_rank_bound", ["(lens : \{sd_ns})", "val(\{word("d")})"])),
      sd_witness(["val(\{word("cnt")})"]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @int.asm_arith_tac,
          seq([sd_witness(state_terms), arw([]), @int.asm_arith_tac]),
        ]),
      ),
    ]),
  )
  // depth_loop body
  let d_here = sd_fr_view(locs, "\{depth_fact} && val(maxd)+1-val(d) == (drank : Num)")
  let d_test_cond = "wasm_bool(word_ugt(\{word("d")},\{word("maxd")}) == false)"
  let d_prep_ctx = seq([
    @logic.have(
      "val(\{word("d")}) <= val(\{word("maxd")})",
      seq([
        @tactics.first_x_assum(t => {
          guard @logic.show(@kernel.concl(t)).contains("word_ugt") else { return @tactics.no_tac }
          @tactics.mp_tac(t)
        }),
        rw([thm("wasm_bool_zero"), thm("val_ugt")]),
        @int.asm_arith_tac,
      ]),
    ),
    sd_fact("sd_shl_2", [word("d")], @int.asm_arith_tac),
    sd_fact("val_add_nowrap", [word("p"), word("toff")], @int.asm_arith_tac),
  ])
  let d_prep = scalar_piece(
    "fr_d_prep",
    depth_in_if,
    tm(sd_fr_view(locs, "\{depth_fact} && val(maxd)+1-val(d) == (drank : Num) && !(\{d_test_cond} == word(0))")),
    depth_then[:20].to_owned(),
    tm(k_enter),
    extra_rules=fr_rules,
    rws=fr_rws,
    vcs=[
      seq([d_prep_ctx, @int.asm_arith_tac]),
      seq([d_prep_ctx, @int.asm_arith_tac]),
      seq([d_prep_ctx, @int.asm_arith_tac]),
      seq([
        d_prep_ctx,
        sd_fact("sd_shl1_val", [word("d")], @int.asm_arith_tac),
        @tactics.assume_tac(at("sd_rank_bound", ["(lens : \{sd_ns})", "val(\{word("d")})"])),
        @tactics.assume_tac(at("sd_at_bound", ["(rows : \{bs})", "64+4*val(\{word("d")})"])),
        @tactics.undisch_tac(tm("sd_canonical((rows : \{bs}),0,(lens : \{sd_ns}),15)")),
        @tactics.disch_then(t => {
          @tactics.strip_assume_tac(
            @simp.rewrite_rule(ths([@arith.thm("ADD_CLAUSES")]))(
              @simp.pure_once_rewrite_rule(ths([thm("sd_canonical")]))(t),
            ),
          )
        }),
        @tactics.first_x_assum(t => {
          guard @basics.is_forall(@kernel.concl(t)) else { return @tactics.no_tac }
          @tactics.mp_tac(@bool.spec(tm("val(\{word("d")})"), t))
        }),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.strip_assume_tac(t))]),
        ),
        @logic.have(
          "EXP(2,val(\{word("d")})) <= EXP(2,9)",
          seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
        ),
        @tactics.pop_assum(t => @tactics.mp_tac(t)),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @tactics.disch_tac,
        @logic.have(
          "val(word_jshl(\{word("d")},word(2)))+0 == 4*val(d) && " +
          "val(word_jshl(d,word(2)))+64 == 64+4*val(d) && " +
          "val(word_jshl(d,word(2)))+128 == 128+4*val(d)",
          @int.asm_arith_tac,
        ),
        @logic.split_conjs(),
        @tactics.exists_tac(tm("(root1 : \{bs})")),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(@int.asm_arith_tac),
            @logic.solve(seq([
              arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
              @tactics.match_mp_tac(@arith.thm("MOD_LT")),
              @int.asm_arith_tac,
            ])),
          ]),
        ),
      ]),
    ],
  )
  let d_inc = scalar_piece(
    "fr_d_inc",
    depth_in_if,
    tm(sd_fr_view(locs, "\{k_base} && val(k) == val(cnt)")),
    depth_then[21:].to_owned(),
    tm(depth_exit),
    rws=fr_rws,
    vcs=[
      seq([
        sd_fact("val_add_nowrap", [word("d"), word("word(1)")], seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac])),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("VAL_WORD_1")]))),
        sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              @tactics.exists_tac(tm("(root1 : \{bs})")),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                  @logic.solve(seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac])),
                  @logic.solve(@tactics.refl_tac),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
    ],
  ).hide_vars(state_vars)
  let d_yes = d_prep.then_(k_piece).then_(d_inc)
  let d_no = scalar_piece(
    "fr_d_no",
    depth_in_if,
    tm(sd_fr_view(locs, "\{depth_fact} && val(maxd)+1-val(d) == (drank : Num) && \{d_test_cond} == word(0)")),
    sd_arms(depth_if, 2),
    tm(depth_exit),
    rws=fr_rws,
    vcs=[
      seq([
        @tactics.exists_tac(tm("(root1 : \{bs})")),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
    ],
  )
  let d_branch = sd_fr_branch(
    depth_if,
    d_test_cond,
    d_yes,
    d_no,
    tm(sd_fr_st(locs, "\{depth_fact} && val(maxd)+1-val(d) == (drank : Num)")),
  )
  let d_head = scalar_piece(
    "fr_d_head",
    depth_ctx,
    tm(d_here),
    depth_body[:4].to_owned(),
    d_branch.entry(),
    rws=fr_rws,
  )
  let d_rank_tac = seq([
    rw([thm("st")]),
    strip,
    arw([]),
    sd_witness(["val(\{word("maxd")})+1-val(\{word("d")})"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([sd_witness(state_terms), arw([]), @int.asm_arith_tac]),
      ]),
    ),
  ])
  let depth_piece = d_head.then_(d_branch).hide_vars(state_vars).ranked(
    "fr_depth_loop",
    "drank",
    "10",
    init_post,
    d_rank_tac,
    seq([
      rw([thm("st")]),
      strip,
      arw([]),
      sd_witness(["val(\{word("maxd")})"]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @int.asm_arith_tac,
          seq([sd_witness(state_terms), arw([]), @int.asm_arith_tac]),
        ]),
      ),
    ]),
  )
  let finish = scalar_piece(
    "fr_finish",
    body,
    tm(sd_fr_view(locs, depth_fact)),
    [],
    a[7],
    vcs=[
      seq([
        @tactics.exists_tac(tm("(root1 : \{bs})")),
        arw([]),
      ]),
    ],
  ).hide_vars(state_vars)
  ctx.finish(f, pre_fill.then_(depth_piece).then_(finish))
}

///|
fn sd_fast_root_entry_body(
  ctx : Calls,
  f : Contract,
  inner : Contract,
) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let n = decoder_manifest.functions[f.index].params.length()
  let params = f.terms()[:n].to_owned()
  let call = ctx.call(body, inner.name, inner.terms(), params)
  let start = scalar_piece(
    f.name + "_args",
    body,
    a[5],
    ops(f)[:n].to_owned(),
    call.entry(),
  )
  let end_ = scalar_piece(
    f.name + "_return",
    body,
    call.exit_(),
    [],
    a[7],
    vcs=[seq([@tactics.exists_tac(tm("(root1 : \{bs})")), arw([])])],
  )
  ctx.finish(f, start.then_(call).then_(end_))
}

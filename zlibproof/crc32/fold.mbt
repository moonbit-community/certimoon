// One cursor for all three loops (4-way 4096-byte striped, 8-byte slice,
// and 1-byte tail). The rank is the number of bytes still unread, independent
// of the incoming public register and alignment.

///|
fn fold_inv(rank : String) -> String {
  let regs = values([
    "crc_cursor(c,input,val(off),i)",
    "word_add(src,word(val(off)+i))",
    "tmp",
    "word(val(n)-i)",
    "t",
    "l5",
    "l6",
    "l7",
    "l8",
    "l9",
  ])
  state_lambda +
  "vs == NIL && (∃ i : Num, ∃ tmp : Word[32], ∃ l5 : Word[32], ∃ l6 : Word[32], ∃ l7 : Word[32], ∃ l8 : Word[32], ∃ l9 : Word[32], lc == \{regs} && i <= val(n) && \{rank} && \{update_limits} && \{update_mem(frame)}(h))"
}

///|
fn fold_rank() -> @tactics.Tactic raise {
  seq([
    strip(),
    arw([]),
    exs(["val((n : Word[32]))-(i : Num)"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          exs([
            "(i : Num)",
            "(tmp : Word[32])",
            "(l5 : Word[32])",
            "(l6 : Word[32])",
            "(l7 : Word[32])",
            "(l8 : Word[32])",
            "(l9 : Word[32])",
          ]),
          arw([]),
        ]),
      ]),
    ),
  ])
}

///|
fn fold_facts() -> @tactics.Tactic raise {
  seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([
          thm("val_ugt"),
          thm("val_ult"),
          @equal.gsym(@words.thm("VAL_EQ")),
          arith("∀ x : Num, ∀ y : Num, (x > y) == (y < x)"),
        ]),
      ),
    ),
    val_words_tac(),
    arw([@arith.thm("ADD_CLAUSES")]),
  ])
}

///|
fn fold_vcs(k : Int) -> Array[@tactics.Tactic] raise {
  let facts = fold_facts()
  let read = seq([facts, @int.asm_arith_tac])
  let index = @tactics.first(
    @list.List(
      ["low", "high"].map(s => {
        solve(seq([@tactics.match_mp_tac(thm("crc_index_" + s)), calc()]))
      }),
    ),
  )
  let step = seq([
    @logic.subst_only("r"),
    facts,
    exs(["(i : Num)+\{k}"]),
    have("(i : Num)+\{k} <= val((n : Word[32]))", @int.asm_arith_tac),
    have(
      "val((off : Word[32]))+(i : Num)+\{k} <= LENGTH((input : \{bs}))",
      @int.asm_arith_tac,
    ),
    have(
      "val((off : Word[32]))+(i : Num) < LENGTH((input : \{bs}))",
      @int.asm_arith_tac,
    ),
    val_words_tac(),
    asimp([
      thm("crc_cursor_eight"),
      thm("crc_cursor_one"),
      thm("crc_byte_table"),
      thm("crc_word_decrement"),
      @arith.thm("ADD_CLAUSES"),
      @words.thm("WORD_ADD"),
      @words.thm("WORD_ADD_ASSOC"),
    ]),
    @int.asm_arith_tac,
  ])
  let done = seq([facts, exs(["(i : Num)"]), arw([]), @int.asm_arith_tac])
  if k == 8 {
    [read, index, index, index, index, read, index, index, index, index, step, done]
  } else {
    [read, index, step, done]
  }
}

///|
fn stripe_inv(rank : String) -> String {
  let s0 = "crc_cursor(c,input,val(off),i+8*j)"
  let s1 = "crc_cursor(word(4294967295),input,val(off)+i+1024,8*j)"
  let s2 = "crc_cursor(word(4294967295),input,val(off)+i+2048,8*j)"
  let s3 = "crc_cursor(word(4294967295),input,val(off)+i+3072,8*j)"
  let regs = values([
    s0,
    "word_add(src,word(val(off)+i+8*j))",
    "tmp",
    "word(val(n)-i)",
    "t",
    "word(1024-8*j)",
    "l6",
    s1,
    s2,
    s3,
  ])
  state_lambda +
  "vs == NIL && (∃ i : Num, ∃ j : Num, ∃ tmp : Word[32], ∃ l6 : Word[32], lc == \{regs} && j <= 128 && i + 4096 <= val(n) && DIV(val(n) - i, 4096) == (r : Num) && \{rank} && \{update_limits} && \{update_mem(frame)}(h))"
}

///|
fn stripe_stage(d0 : Int, d1 : Int, d2 : Int, d3 : Int) -> String {
  let s0 = if d0 == 0 {
    "crc_cursor(c,input,val(off),i+8*j)"
  } else {
    "crc_cursor(c,input,val(off),i+8*j+\{d0})"
  }
  let s1 = if d1 == 0 {
    "crc_cursor(word(4294967295),input,val(off)+i+1024,8*j)"
  } else {
    "crc_cursor(word(4294967295),input,val(off)+i+1024,8*j+\{d1})"
  }
  let s2 = if d2 == 0 {
    "crc_cursor(word(4294967295),input,val(off)+i+2048,8*j)"
  } else {
    "crc_cursor(word(4294967295),input,val(off)+i+2048,8*j+\{d2})"
  }
  let s3 = if d3 == 0 {
    "crc_cursor(word(4294967295),input,val(off)+i+3072,8*j)"
  } else {
    "crc_cursor(word(4294967295),input,val(off)+i+3072,8*j+\{d3})"
  }
  let regs = values([
    s0,
    "word_add(src,word(val(off)+i+8*j))",
    "tmp",
    "word(val(n)-i)",
    "t",
    "word(1024-8*j)",
    "l6",
    s1,
    s2,
    s3,
  ])
  state_lambda +
  "vs == NIL && (∃ i : Num, ∃ j : Num, ∃ tmp : Word[32], ∃ l6 : Word[32], lc == \{regs} && j < 128 && 128 - j == (rs : Num) && i + 4096 <= val(n) && DIV(val(n) - i, 4096) == (r : Num) && \{update_limits} && \{update_mem(frame)}(h))"
}

///|
fn stripe_rank() -> @tactics.Tactic raise {
  seq([
    strip(),
    arw([]),
    exs(["128-(j : Num)"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          exs(["(i : Num)", "(j : Num)", "(tmp : Word[32])", "(l6 : Word[32])"]),
          arw([]),
        ]),
      ]),
    ),
  ])
}

///|
fn one_stripe_vcs(off_k : Int) -> Array[@tactics.Tactic] raise {
  let facts = fold_facts()
  let read = seq([facts, @int.asm_arith_tac])
  let index = @tactics.first(
    @list.List(
      ["low", "high"].map(s => {
        solve(seq([@tactics.match_mp_tac(thm("crc_index_" + s)), calc()]))
      }),
    ),
  )
  let bound = if off_k == 0 {
    "val((off : Word[32]))+((i : Num)+8*(j : Num))+8 <= LENGTH((input : \{bs}))"
  } else {
    "(val((off : Word[32]))+(i : Num)+\{off_k})+8*(j : Num)+8 <= LENGTH((input : \{bs}))"
  }
  let extra = if off_k == 0 {
    []
  } else {
    [
      have(
        "val((off : Word[32]))+(i : Num)+8*(j : Num)+\{off_k} == (val(off)+i+\{off_k})+8*j && val(off)+i+8*j+\{off_k + 4} == (val(off)+i+\{off_k})+8*j+4",
        @int.asm_arith_tac,
      ),
    ]
  }
  let finish = seq(
    [
      facts,
      exs(["(i : Num)", "(j : Num)"]),
      have(bound, @int.asm_arith_tac),
      val_words_tac(),
    ] +
    extra +
    [
      asimp([
        thm("crc_cursor_eight"),
        @arith.thm("ADD_CLAUSES"),
        @arith.thm("ADD_ASSOC"),
        @words.thm("WORD_ADD"),
        @words.thm("WORD_ADD_ASSOC"),
      ]),
      @int.asm_arith_tac,
    ],
  )
  [read, index, index, index, index, read, index, index, index, index, finish]
}

///|
fn shift_inv(rank : String) -> String {
  let regs = values([
    "m",
    "ptr",
    "acc",
    "rm",
    "t",
    "word(k)",
    "crc_bits(8192+(32-k),word(2147483648))",
    "l7",
    "l8",
    "l9",
  ])
  state_lambda +
  "vs == NIL && (∃ k : Num, ∃ m : Word[32], ∃ acc : Word[32], lc == \{regs} && k <= 32 && MOD(val(m),EXP(2,32-k)) == 0 && word_xor(acc,crc_bits(8192+(32-k),m)) == crc_bits(8192,x) && \{rank} && (fp : \{rty})(gs,ms,h))"
}

///|
fn shift_rank() -> @tactics.Tactic raise {
  seq([
    strip(),
    arw([]),
    exs(["(k : Num)"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([exs(["(k : Num)", "(m : Word[32])", "(acc : Word[32])"]), arw([])]),
      ]),
    ),
  ])
}

///|
/// Prove the 32-step GF(2) shift-1024 loop once for arbitrary registers,
/// heap predicate, and enclosing label list.
fn prove_shift_loop(code : @kernel.Term) -> Fragment raise {
  let svars = "∀ x : Word[32], ∀ ptr : Word[32], ∀ rm : Word[32], ∀ t : Word[32], ∀ l7 : Word[32], ∀ l8 : Word[32], ∀ l9 : Word[32], ∀ fp : \{rty}, ∀ rp : \{sassn}, ∀ ls : List[\{sassn}], "
  let before = shift_inv("k == (rk : Num)")
  let dec = shift_inv("k < (rk : Num)")
  let init = shift_inv("k < 33")
  let done = shift_inv("k == 0")
  let step_vc = seq([
    have(
      "0 < (rk : Num)",
      seq([
        @class.asm_cases_tac(tm("(rk : Num) == 0")),
        @tactics.first(
          @list.List([
            solve(
              seq([
                @tactics.undisch_tac(tm("!((word((rk : Num)) : Word[32]) == word(0))")),
                arw([]),
              ]),
            ),
            solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
    ),
    exs(["(rk : Num) - 1"]),
    have("32 - ((rk : Num) - 1) == (32 - rk) + 1", @int.asm_arith_tac),
    have("8192 + ((32 - (rk : Num)) + 1) == (8192 + (32 - rk)) + 1", @int.asm_arith_tac),
    have(
      "crc_bit(crc_bits(8192+(32-(rk : Num)),word(2147483648))) == crc_bits((8192+(32-rk))+1,word(2147483648))",
      seq([
        @tactics.conv_tac(@equal.rand_conv(@simp.rewr_conv(thm("crc_bits_add")))),
        rw([thm("crc_bits_one")]),
      ]),
    ),
    have(
      "MOD(val(word_jshl((m : Word[32]),word(1))),EXP(2,(32-(rk : Num))+1)) == 0",
      seq([@tactics.match_mp_tac(thm("crc_shl1_mod")), arw([]), @int.asm_arith_tac]),
    ),
    have(
      "word_xor(word_xor((acc : Word[32]),word_mul(crc_bits(8192+(32-(rk : Num)),word(2147483648)),word_jushr((m : Word[32]),word(31)))),crc_bits((8192+(32-rk))+1,word_jshl(m,word(1)))) == crc_bits(8192,(x : Word[32]))",
      seq([
        @tactics.mp_tac(
          at("crc_shift_step", [
            "8192+(32-(rk : Num))",
            "(m : Word[32])",
            "(acc : Word[32])",
            "crc_bits(8192+(32-rk),word(2147483648))",
          ]),
        ),
        arw([]),
      ]),
    ),
    have(
      "word_sub((word((rk : Num)) : Word[32]),word(1)) == word(rk - 1)",
      seq([
        @tactics.mp_tac(at("crc_word_decrement", ["(rk : Num)", "0", "1"])),
        have("0 + 1 <= (rk : Num)", @int.asm_arith_tac),
        arw([@arith.thm("SUB_0"), @arith.thm("ADD_CLAUSES")]),
      ]),
    ),
    arw([thm("crc_machine_bit")]),
    @int.asm_arith_tac,
  ])
  let exit_vc = seq([
    have("val((word((rk : Num)) : Word[32])) == val((word(0) : Word[32]))", arw([])),
    have(
      "val((word((rk : Num)) : Word[32])) == rk && val((word(0) : Word[32])) == 0",
      seq([
        rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        calc(),
        have("(rk : Num) < 4294967296", @int.asm_arith_tac),
        asimp([@arith.thm("MOD_LT")]),
      ]),
    ),
    have("(rk : Num) == 0", @int.asm_arith_tac),
    @logic.subst_only("rk"),
    arw([]),
  ])
  let body = fragment(
    "crc_shift_step_body",
    svars + "∀ rk : Num, ",
    "rp",
    before,
    @basics.dest_list(code).to_array(),
    done,
    "CONS(\{dec},ls)",
    [@int.asm_arith_tac, step_vc, exit_vc],
  )
  body.ranked("crc_shift_loop", "rk", "32", init, shift_rank(), shift_rank())
}

///|
fn comb_state(c0_expr : String) -> String {
  let ptr = "word_add((src : Word[32]),(word(val((off : Word[32]))+(i : Num)+1024) : Word[32]))"
  let rem = "(word(val((n : Word[32]))-(i : Num)) : Word[32])"
  let s1 = "crc_upd(word(0),take(1024,drop(val((off : Word[32]))+(i : Num)+1024,(input : \{bs}))))"
  let s2 = "crc_upd(word(0),take(1024,drop(val((off : Word[32]))+(i : Num)+2048,(input : \{bs}))))"
  let s3 = "crc_upd(word(0),take(1024,drop(val((off : Word[32]))+(i : Num)+3072,(input : \{bs}))))"
  let regs = values([c0_expr, ptr, "tmp", rem, "t", "l5", "l6", s1, s2, s3])
  state_lambda +
  "vs == NIL && (∃ i : Num, ∃ tmp : Word[32], ∃ l5 : Word[32], ∃ l6 : Word[32], lc == \{regs} && i + 4096 <= val(n) && DIV(val(n) - i, 4096) == (r : Num) && \{update_limits} && \{update_mem(frame)}(h))"
}

///|
fn comb_shift_state(c0_expr : String, rank : String) -> String {
  let ptr = "word_add((src : Word[32]),(word(val((off : Word[32]))+(i : Num)+1024) : Word[32]))"
  let rem = "(word(val((n : Word[32]))-(i : Num)) : Word[32])"
  let s1 = "crc_upd(word(0),take(1024,drop(val((off : Word[32]))+(i : Num)+1024,(input : \{bs}))))"
  let s2 = "crc_upd(word(0),take(1024,drop(val((off : Word[32]))+(i : Num)+2048,(input : \{bs}))))"
  let s3 = "crc_upd(word(0),take(1024,drop(val((off : Word[32]))+(i : Num)+3072,(input : \{bs}))))"
  let regs = values([
    "m",
    ptr,
    "acc",
    rem,
    "t",
    "word(k)",
    "crc_bits(8192+(32-k),word(2147483648))",
    s1,
    s2,
    s3,
  ])
  state_lambda +
  "vs == NIL && (∃ i : Num, ∃ k : Num, ∃ m : Word[32], ∃ acc : Word[32], lc == \{regs} && i + 4096 <= val(n) && DIV(val(n) - i, 4096) == (r : Num) && k <= 32 && MOD(val(m),EXP(2,32-k)) == 0 && word_xor(acc,crc_bits(8192+(32-k),m)) == crc_bits(8192,\{c0_expr}) && \{rank} && \{update_limits} && \{update_mem(frame)}(h))"
}

///|
fn combine_stage(
  stage : Int,
  rvars : String,
  c0_expr : String,
  ci_expr : String,
  ls : String,
  enter_ops : Array[@kernel.Term],
  shift_loop : Fragment,
  xor_ops : Array[@kernel.Term],
) -> Fragment raise {
  let ptr = "word_add((src : Word[32]),(word(val((off : Word[32]))+(i : Num)+1024) : Word[32]))"
  let rem = "(word(val((n : Word[32]))-(i : Num)) : Word[32])"
  let s1 = "crc_upd(word(0),take(1024,drop(val((off : Word[32]))+(i : Num)+1024,(input : \{bs}))))"
  let s2 = "crc_upd(word(0),take(1024,drop(val((off : Word[32]))+(i : Num)+2048,(input : \{bs}))))"
  let s3 = "crc_upd(word(0),take(1024,drop(val((off : Word[32]))+(i : Num)+3072,(input : \{bs}))))"
  let pre = comb_state(c0_expr)
  let mid_init = comb_shift_state(c0_expr, "k < 33")
  let mid_done = comb_shift_state(c0_expr, "k == 0")
  let post = comb_state("word_xor(crc_bits(8192,\{c0_expr}),\{ci_expr})")

  let enter = fragment(
    "crc_combine_enter_\{stage}",
    rvars,
    "rp",
    pre,
    enter_ops,
    mid_init,
    ls,
    [
      seq([
        exs(["(i : Num)", "32"]),
        arw([
          thm("crc_k1024"),
          @arith.thm("SUB_REFL"),
          @arith.thm("ADD_CLAUSES"),
          @arith.thm("EXP"),
          @arith.thm("MOD_1"),
          @words.thm("WORD_XOR_0"),
        ]),
        @int.asm_arith_tac,
      ]),
    ],
  )

  let finish = fragment(
    "crc_combine_xor_\{stage}",
    rvars,
    "rp",
    mid_done,
    xor_ops,
    post,
    ls,
    [
      seq([
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@arith.thm("SUB_0")]))),
        have(
          "(m : Word[32]) == word(0)",
          seq([
            @tactics.match_mp_tac(thm("crc_mod_2p32_zero")),
            arw([]),
          ]),
        ),
        @logic.subst_only("m"),
        have(
          "(acc : Word[32]) == crc_bits(8192,\{c0_expr})",
          seq([
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(
                ths([thm("crc_bits_zero"), @words.thm("WORD_XOR_0")]),
              ),
            ),
            arw([]),
          ]),
        ),
        exs(["(i : Num)"]),
        arw([]),
      ]),
    ],
  )

  let enter_a = @basics.strip_comb(@kernel.concl(enter.safe)).1.to_array()
  let finish_a = @basics.strip_comb(@kernel.concl(finish.safe)).1.to_array()
  let mid_init_tm = enter_a[7]
  let mid_done_tm = finish_a[5]
  let ls_tm = enter_a[8]

  // Instantiate shift_loop for fixed i, then existentially abstract i via sl_pre_g + sl_term!
  let mem_fr = region("(h0 : \{heap}) => ((i : Num) + 4096 <= val((n : Word[32])) && DIV(val((n : Word[32])) - (i : Num), 4096) == (r : Num) && \{update_limits}) && \{update_mem(frame)}(h0)")
  let inst_map = @list.List([
    (tm("(\{c0_expr} : Word[32])"), tm("(x : Word[32])")),
    (tm(ptr), tm("(ptr : Word[32])")),
    (tm(rem), tm("(rm : Word[32])")),
    (tm(s1), tm("(l7 : Word[32])")),
    (tm(s2), tm("(l8 : Word[32])")),
    (tm(s3), tm("(l9 : Word[32])")),
    (tm("(\{mem_fr} : \{rty})"), tm("(fp : \{rty})")),
    (ls_tm, tm("(ls : List[\{sassn}])")),
  ])
  let sh_safe_i = @equal.conv_rule(beta(), @kernel.inst_rule(inst_map, shift_loop.safe))
  let sh_term_i = @equal.conv_rule(beta(), @kernel.inst_rule(inst_map, shift_loop.term))
  let sh_code = @basics.strip_comb(@kernel.concl(sh_safe_i)).1.to_array()[6]
  let sh_b = @kernel.rand(@kernel.concl(sh_term_i))
  let sh_a = @basics.strip_comb(@kernel.concl(sh_safe_i)).1.to_array()

  let vs_v = tm("(vs : List[Value])")
  let lc_v = tm("(lc : List[Value])")
  let gs_v = tm("(gs : List[Value])")
  let ms_v = tm("(ms : Num)")
  let h_v = tm("(h : \{heap})")
  let i_v = tm("(i : Num)")
  let ex_pre = @equal.rhs(
    @kernel.concl(
      beta()(
        @basics.list_mk_abs(
          @list.List([vs_v, lc_v, gs_v, ms_v, h_v]),
          @bool.mk_exists(
            i_v,
            @basics.list_mk_comb(sh_a[5], @list.List([vs_v, lc_v, gs_v, ms_v, h_v])),
          ),
        ),
      ),
    ),
  )

  // Lift ∃ i out of sh_safe_i using sl_pre_g
  let sh_safe = @tactics.prove(
    @basics.list_mk_icomb(
      "sl_triple_g",
      @list.List(sh_a[:5].to_owned() + [mid_init_tm, sh_code, mid_done_tm, ls_tm]),
    ),
    seq([
      @tactics.match_mp_tac(thm("sl_pre_g")),
      @tactics.exists_tac(ex_pre),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([@logic.beta_goal(), strip(), exs(["(i : Num)"]), arw([]), exs(["(k : Num)", "(m : Word[32])", "(acc : Word[32])"]), arw([])]),
          seq([
            @logic.intro_tac(),
            @tactics.match_mp_tac(thm("sl_conseq_g")),
            @tactics.exists_tac(sh_a[5]),
            @tactics.exists_tac(sh_a[7]),
            @tactics.exists_tac(sh_a[8]),
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                solve(@tactics.accept_tac(sh_safe_i)),
                solve(seq([@logic.beta_goal(), strip(), arw([])])),
                solve(seq([@logic.beta_goal(), strip(), arw([]), exs(["(i : Num)", "(k : Num)", "(m : Word[32])", "(acc : Word[32])"]), arw([])])),
                solve(rw([@lists.thm("LENGTH")])),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  // Lift ∃ i out of sh_term_i by unfolding sl_term (explicit witnesses, no meson)
  let ok_tm = @kernel.concl(ok_specs())
  let sh_term = @bool.mp(
    @tactics.prove(
      @bool.mk_imp(
        ok_tm,
        @basics.list_mk_icomb(
          "sl_term",
          @list.List([sh_a[1], sh_a[2], sh_a[3], mid_init_tm, sh_code, sh_b]),
        ),
      ),
      seq([
        @tactics.disch_tac,
        rw([thm("sl_term"), thm("keep"), thm("lift"), thm("star")]),
        strip(),
        @tactics.mp_tac(@bool.gen(i_v, @bool.disch(ok_tm, sh_term_i))),
        @tactics.disch_then(t => @tactics.mp_tac(@bool.spec(i_v, t))),
        arw([thm("sl_term"), thm("keep"), thm("lift"), thm("star")]),
        @tactics.disch_then(t => @tactics.match_mp_tac(t)),
        exs(["(fr : \{hprop})"]),
        arw([]),
        exs(["(j : Num)"]),
        arw([]),
        exs(["(h1 : \{heap})", "(h2 : \{heap})"]),
        arw([]),
        @logic.beta_goal(),
        exs(["(k : Num)", "(m : Word[32])", "(acc : Word[32])"]),
        arw([]),
        exs(["(h1' : \{heap})", "(h2' : \{heap})"]),
        arw([]),
        exs(["(h1'' : \{heap})", "(h2'' : \{heap})"]),
        arw([]),
      ]),
    ),
    ok_specs(),
  )
  let sh_frag = Fragment::{ safe: sh_safe, term: sh_term }
  enter.then_(sh_frag).then_(finish)
}

///|
fn guarded_pre(p : String, q : String) -> String {
  let nil = (s : String) => {
    s
    .strip_prefix(state_lambda)
    .unwrap()
    .to_owned()
    .replace_all(old="vs == NIL", new="(NIL : List[Value]) == NIL")
  }
  state_lambda +
  "∃ flag : Word[32], vs == \{values(["flag"])} && (if flag == word(0) { \{nil(q)} } else { \{nil(p)} })"
}

///|
fn prove_fold(f : FunctionSpec) -> Fragment raise {
  let vars = f.binders().map(v => "∀ \{v}, ").join("") + "∀ rp : \{sassn}, "
  let rvars = vars + "∀ r : Num, "
  let p = body_pre("(\{f.pre})", "args", f.zeros())
  let q = body_post("(\{f.post})")
  let all_code = @wasm.code_of_wat(role("fold").wat)
  let (start, fw_loop_code, after_fw) = split_loop(all_code)
  let (gap1, eight, after_eight) = split_loop(
    @lists.mk_list(@list.List(after_fw), @kernel.type_of(after_fw[0])),
  )
  assert_true(gap1.is_empty())
  let (gap2, tail, finish) = split_loop(
    @lists.mk_list(@list.List(after_eight), @kernel.type_of(after_eight[0])),
  )
  assert_true(gap2.is_empty())

  let init = fold_inv("val(n)-i < val(n)+1")
  let completed = fold_inv("val(n) <= i")
  let pre = fragment(
    "crc_fold_enter",
    vars + "∀ args : List[Value], ",
    "rp",
    p,
    start,
    init,
    "[rp]",
    [
      seq([
        exs(["0"]),
        rw([
          thm("crc_cursor_start"),
          @arith.thm("SUB_0"),
          @arith.thm("ADD_CLAUSES"),
          @words.thm("WORD_VAL"),
          @words.thm("WORD_ADD_0"),
        ]),
        @int.asm_arith_tac,
      ]),
    ],
    rws=[thm("xor_ones")],
  )

  // Decompose fw_loop_code:
  // [Local_get(3), Const(4096), Binop(lt_u), Testop(eqz), If(Tbv(NONE), if_body, NIL)]
  let fw_ops = @basics.dest_list(fw_loop_code).to_array()
  assert_true(fw_ops.length() == 5)
  let fw_guard_ops = fw_ops[:4].to_owned()
  let if_args = @basics.strip_comb(fw_ops[4]).1.to_array()
  let if_body = if_args[1]
  // Decompose if_body:
  // [<stripe_enter>, Loop(stripe), <comb1_enter>, Loop(sh1), <comb1_xor+comb2_enter>, Loop(sh2), <comb2_xor+comb3_enter>, Loop(sh3), <comb3_xor+fw_exit>]
  let (stripe_enter_ops, stripe_loop_code, after_stripe) = split_loop(if_body)
  let (comb1_enter, sh1_code, after_sh1) = split_loop(
    @lists.mk_list(@list.List(after_stripe), @kernel.type_of(after_stripe[0])),
  )
  let (comb1_xor_and_comb2_enter, sh2_code, after_sh2) = split_loop(
    @lists.mk_list(@list.List(after_sh1), @kernel.type_of(after_sh1[0])),
  )
  let (comb2_xor_and_comb3_enter, sh3_code, after_sh3) = split_loop(
    @lists.mk_list(@list.List(after_sh2), @kernel.type_of(after_sh2[0])),
  )
  assert_true(@basics.aconv(sh1_code, sh2_code))
  assert_true(@basics.aconv(sh1_code, sh3_code))
  let comb1_xor = comb1_xor_and_comb2_enter[:4].to_owned()
  let comb2_enter = comb1_xor_and_comb2_enter[4:].to_owned()
  let comb2_xor = comb2_xor_and_comb3_enter[:4].to_owned()
  let comb3_enter = comb2_xor_and_comb3_enter[4:].to_owned()
  let comb3_xor = after_sh3[:4].to_owned()
  let fw_exit_ops = after_sh3[4:].to_owned()

  let lookups = ["low7", "low6", "low5", "high4", "low3", "low2", "low1", "high0", "low0"]
  let lookup_rws = [thm("crc_slices_length")] + lookups.map(s => thm("crc_lookup_" + s))

  // Prove the shared 32-step shift-1024 loop ONCE
  let shift_loop = prove_shift_loop(sh1_code)

  let fw_before = fold_inv("DIV(val(n)-i,4096) == (r : Num)")
  let fw_dec = fold_inv("DIV(val(n)-i,4096) < (r : Num)")
  let fw_loop_ls = "[\{fw_dec},rp]"
  let fw_if_ls = "[\{init},\{fw_dec},rp]"
  let fw_entered = fold_inv("i + 4096 <= val(n) && DIV(val(n)-i,4096) == (r : Num)")
  let fw_guarded = guarded_pre(fw_entered, init)

  let fw_guard = fragment(
    "crc_fourway_guard",
    rvars,
    "rp",
    fw_before,
    fw_guard_ops,
    fw_guarded,
    fw_loop_ls,
    [
      seq([
        rw([thm("wasm_bool_zero"), thm("val_ult")]),
        fold_facts(),
        @class.cond_cases_tac,
        seq([
          fold_facts(),
          exs(["(i : Num)"]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ],
  )

  let st_init = stripe_inv("128-j < 129")
  let st_before = stripe_inv("128-j == (rs : Num)")
  let st_dec = stripe_inv("128-j < (rs : Num)")
  let st_done = stripe_inv("128 <= j")

  let fw_enter = fragment(
    "crc_fourway_enter",
    rvars,
    "rp",
    fw_entered,
    stripe_enter_ops,
    st_init,
    fw_if_ls,
    [
      seq([
        exs(["(i : Num)", "0"]),
        have("word_not((word(4294967295) : Word[32])) == word(0)", seq([rw([@equal.gsym(thm("xor_ones"))]), @words.word_bitwise_tac])),
        arw([
          thm("crc_cursor_start"),
          @arith.thm("MULT_CLAUSES"),
          @arith.thm("SUB_0"),
          @arith.thm("ADD_CLAUSES"),
        ]),
        @int.asm_arith_tac,
      ]),
    ],
  )

  // Decompose stripe_loop_code: [Local_get(5), If(Tbv(NONE), st_if_body, NIL)]
  // Split st_if_body at the 4 Local_set ends of stripes 0..3 so each fragment is ~55 ops.
  let st_ops = @basics.dest_list(stripe_loop_code).to_array()
  assert_true(st_ops.length() == 2)
  let st_if_body = @basics.dest_list(@basics.strip_comb(st_ops[1]).1.to_array()[1]).to_array()
  let set_cuts : Array[Int] = []
  for idx, op in st_if_body {
    if @logic.head_name(op) == "Local_set" {
      let arg = @basics.strip_comb(op).1.to_array()[0]
      let s = @term_syntax.print_term(arg)
      if s == "0" || s == "7" || s == "8" || s == "9" {
        set_cuts.push(idx + 1)
      }
    }
  }
  assert_true(set_cuts.length() == 4)
  let st_s0_ops = st_if_body[:set_cuts[0]].to_owned()
  let st_s1_ops = st_if_body[set_cuts[0]:set_cuts[1]].to_owned()
  let st_s2_ops = st_if_body[set_cuts[1]:set_cuts[2]].to_owned()
  let st_s3_ops = st_if_body[set_cuts[2]:set_cuts[3]].to_owned()
  let st_adv_ops = st_if_body[set_cuts[3]:].to_owned()

  let st_loop_ls = "CONS(\{st_dec},\{fw_if_ls})"
  let st_if_ls = "CONS(\{st_done},\{st_loop_ls})"
  let st_rules = ["st_crc_tab_load", "crc_input_load"] + @logic.step_rules
  let st_vars = rvars + "∀ rs : Num, "

  let st_stage0 = stripe_stage(0, 0, 0, 0)
  let st_stage1 = stripe_stage(8, 0, 0, 0)
  let st_stage2 = stripe_stage(8, 8, 0, 0)
  let st_stage3 = stripe_stage(8, 8, 8, 0)
  let st_stage4 = stripe_stage(8, 8, 8, 8)

  let st_guard = fragment(
    "crc_stripe_guard",
    st_vars,
    "rp",
    st_before,
    [st_ops[0]],
    guarded_pre(st_stage0, st_done),
    st_loop_ls,
    [
      seq([
        fold_facts(),
        @class.cond_cases_tac,
        seq([
          fold_facts(),
          exs(["(i : Num)", "(j : Num)"]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ],
  )
  let st_f0 = fragment(
    "crc_stripe_0",
    st_vars,
    "rp",
    st_stage0,
    st_s0_ops,
    st_stage1,
    st_if_ls,
    one_stripe_vcs(0),
    rules=st_rules,
    rws=lookup_rws,
  )
  let st_f1 = fragment(
    "crc_stripe_1",
    st_vars,
    "rp",
    st_stage1,
    st_s1_ops,
    st_stage2,
    st_if_ls,
    one_stripe_vcs(1024),
    rules=st_rules,
    rws=lookup_rws,
  )
  let st_f2 = fragment(
    "crc_stripe_2",
    st_vars,
    "rp",
    st_stage2,
    st_s2_ops,
    st_stage3,
    st_if_ls,
    one_stripe_vcs(2048),
    rules=st_rules,
    rws=lookup_rws,
  )
  let st_f3 = fragment(
    "crc_stripe_3",
    st_vars,
    "rp",
    st_stage3,
    st_s3_ops,
    st_stage4,
    st_if_ls,
    one_stripe_vcs(3072),
    rules=st_rules,
    rws=lookup_rws,
  )
  let st_adv = fragment(
    "crc_stripe_adv",
    st_vars,
    "rp",
    st_stage4,
    st_adv_ops,
    st_done,
    st_if_ls,
    [
      seq([
        @logic.subst_only("rs"),
        fold_facts(),
        exs(["(i : Num)", "(j : Num)+1"]),
        have("8 * ((j : Num) + 1) == 8 * j + 8", @int.asm_arith_tac),
        have(
          "word_sub((word(1024 - 8 * (j : Num)) : Word[32]), word(8)) == word(1024 - (8 * j + 8))",
          seq([
            @tactics.mp_tac(at("crc_word_decrement", ["1024", "8 * (j : Num)", "8"])),
            have("8 * (j : Num) + 8 <= 1024", @int.asm_arith_tac),
            arw([]),
          ]),
        ),
        val_words_tac(),
        asimp([
          @arith.thm("ADD_CLAUSES"),
          @arith.thm("ADD_ASSOC"),
          @words.thm("WORD_ADD"),
          @words.thm("WORD_ADD_ASSOC"),
        ]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let stripe_body = st_guard.then_(st_f0.then_(st_f1).then_(st_f2).then_(st_f3).then_(st_adv).guarded())
  let stripe_loop = stripe_body.ranked(
    "crc_stripe_loop",
    "rs",
    "128",
    st_init,
    stripe_rank(),
    stripe_rank(),
  )

  let s0 = "crc_cursor((c : Word[32]),(input : \{bs}),val((off : Word[32])),(i : Num)+1024)"
  let s1 = "crc_upd(word(0),take(1024,drop(val((off : Word[32]))+(i : Num)+1024,(input : \{bs}))))"
  let s2 = "crc_upd(word(0),take(1024,drop(val((off : Word[32]))+(i : Num)+2048,(input : \{bs}))))"
  let s3 = "crc_upd(word(0),take(1024,drop(val((off : Word[32]))+(i : Num)+3072,(input : \{bs}))))"
  let pre_comb = comb_state(s0)
  let bridge_th = @tactics.prove(
    tm("\{rvars}∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, (\{st_done})(vs,lc,gs,ms,h) → (\{pre_comb})(vs,lc,gs,ms,h)"),
    seq([
      @logic.beta_goal(),
      strip(),
      have("(j : Num) == 128", @int.asm_arith_tac),
      @logic.subst_only("j"),
      arw([]),
      exs(["(i : Num)", "(tmp : Word[32])", "(word(0) : Word[32])", "(l6 : Word[32])"]),
      have("word_not((word(4294967295) : Word[32])) == word(0)", seq([rw([@equal.gsym(thm("xor_ones"))]), @words.word_bitwise_tac])),
      have("8 * 128 == 1024", calc()),
      arw([thm("crc_cursor"), @arith.thm("SUB_REFL")]),
    ]),
  )
  let bridge_spec = @bool.spec_all(bridge_th)
  let st_a = @basics.strip_comb(@kernel.concl(stripe_loop.safe)).1.to_array()
  let st_safe_bridged = @tactics.prove(
    @basics.list_mk_icomb(
      "sl_triple_g",
      @list.List(st_a[:7].to_owned() + [tm(pre_comb), st_a[8]]),
    ),
    seq([
      @tactics.match_mp_tac(thm("sl_conseq_g")),
      @tactics.exists_tac(st_a[5]),
      @tactics.exists_tac(st_a[7]),
      @tactics.exists_tac(st_a[8]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(@tactics.accept_tac(stripe_loop.safe)),
          solve(seq([strip(), arw([])])),
          solve(seq([strip(), @tactics.match_mp_tac(bridge_spec), arw([])])),
          solve(rw([@lists.thm("LENGTH")])),
          solve(seq([strip(), arw([])])),
        ]),
      ),
    ]),
  )
  let stripe_bridged = Fragment::{ safe: st_safe_bridged, term: stripe_loop.term }

  let c1_expr = "word_xor(crc_bits(8192,\{s0}),\{s1})"
  let c2_expr = "word_xor(crc_bits(8192,\{c1_expr}),\{s2})"
  let c3_expr = "word_xor(crc_bits(8192,\{c2_expr}),\{s3})"
  let comb1 = combine_stage(1, rvars, s0, s1, fw_if_ls, comb1_enter, shift_loop, comb1_xor)
  let comb2 = combine_stage(2, rvars, c1_expr, s2, fw_if_ls, comb2_enter, shift_loop, comb2_xor)
  let comb3 = combine_stage(3, rvars, c2_expr, s3, fw_if_ls, comb3_enter, shift_loop, comb3_xor)
  let post_comb = comb_state(c3_expr)

  let fw_exit = fragment(
    "crc_fourway_exit",
    rvars,
    "rp",
    post_comb,
    fw_exit_ops,
    init,
    fw_if_ls,
    [
      seq([
        @logic.subst_only("r"),
        exs(["(i : Num)+4096"]),
        have("val((off : Word[32]))+(i : Num)+4096 <= LENGTH((input : \{bs}))", @int.asm_arith_tac),
        have("val((off : Word[32]))+(i : Num)+1024+3072 == val(off)+i+4096", @int.asm_arith_tac),
        have(
          "DIV(val((n : Word[32]))-((i : Num)+4096),4096) < DIV(val(n)-i,4096)",
          seq([
            have("val((n : Word[32]))-((i : Num)+4096) == (val(n)-i)-4096", @int.asm_arith_tac),
            arw([]),
            @tactics.match_mp_tac(thm("crc_div4096_step")),
            @int.asm_arith_tac,
          ]),
        ),
        val_words_tac(),
        asimp([
          thm("crc_combine_4way"),
          thm("crc_word_decrement"),
          @arith.thm("ADD_CLAUSES"),
          @arith.thm("ADD_ASSOC"),
          @equal.gsym(@words.thm("WORD_ADD")),
          @equal.gsym(@words.thm("WORD_ADD_ASSOC")),
        ]),
        @int.asm_arith_tac,
      ]),
    ],
  )

  let fw_rank = () => {
    seq([
      strip(),
      arw([]),
      exs(["DIV(val((n : Word[32]))-(i : Num),4096)"]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.mp_tac(at("crc_div4096_mono", ["val((n : Word[32]))-(i : Num)", "val((n : Word[32]))"])),
            have("val((n : Word[32]))-(i : Num) <= val(n)", @int.asm_arith_tac),
            arw([]),
            @int.asm_arith_tac,
          ]),
          seq([
            exs([
              "(i : Num)",
              "(tmp : Word[32])",
              "(l5 : Word[32])",
              "(l6 : Word[32])",
              "(l7 : Word[32])",
              "(l8 : Word[32])",
              "(l9 : Word[32])",
            ]),
            arw([]),
          ]),
        ]),
      ),
    ])
  }
  let fw_if = fw_enter
    .then_(stripe_bridged)
    .then_(comb1)
    .then_(comb2)
    .then_(comb3)
    .then_(fw_exit)
    .guarded()
  let fw_body = fw_guard.then_(fw_if)
  let fourway_raw = fw_body.ranked(
    "crc_fourway_loop",
    "r",
    "DIV(val((n : Word[32])),4096)",
    init,
    fw_rank(),
    fw_rank(),
  )
  let fw_ta = @basics.strip_comb(@kernel.concl(fourway_raw.term)).1.to_array()
  let fw_lin = tm("39249 + 10 * val((n : Word[32]))")
  let fw_term_lin = @bool.mp(
    @bool.mp(
      @bool.ispecl(@list.List(fw_ta + [fw_lin]), thm("crc_term_mono")),
      @bool.ispec(tm("val((n : Word[32]))"), thm("crc_div4096_bound")),
    ),
    fourway_raw.term,
  )
  let fourway = Fragment::{ safe: fourway_raw.safe, term: fw_term_lin }

  let run = (k : Int, code : @kernel.Term, after : String) => {
    let name = "crc_fold_\{k}"
    let before = fold_inv("val(n)-i == (r : Num)")
    let dec = fold_inv("val(n)-i < (r : Num)")
    let b = fragment(
      name,
      vars + "∀ r : Num, ",
      "rp",
      before,
      @basics.dest_list(code).to_array(),
      after,
      "[\{dec},rp]",
      fold_vcs(k),
      rules=["st_crc_tab_load", "crc_input_load", "st_crc_byte_load"] + @logic.step_rules,
      rws=lookup_rws,
    )
    b.ranked(name + "_loop", "r", "val((n : Word[32]))", init, fold_rank(), fold_rank())
  }
  let words = run(8, eight, init)
  let bytes = run(1, tail, completed)
  let end = fragment(
    "crc_fold_finish",
    vars,
    "rp",
    completed,
    finish,
    q,
    "[rp]",
    [
      seq([
        have("(i : Num) == val((n : Word[32]))", @int.asm_arith_tac),
        arw([thm("crc32_public"), thm("crc_cursor")]),
      ]),
    ],
    rws=[thm("xor_ones")],
  )
  share_fold(pre.then_(fourway).then_(words).then_(bytes).then_(end))
}

///|
let shared_fold : Ref[Fragment?] = Ref::{ val: None }

///|
fn share_fold(proof : Fragment) -> Fragment {
  shared_fold.val = Some(proof)
  proof
}

///|
/// Other closures can specialize this proof of the extracted instruction
/// list to their own call environment and return assertion. The consumer
/// must establish equality with its own extracted code in the kernel.
pub fn fold_proof() -> (String, String, @kernel.Thm, @kernel.Thm) raise {
  load()
  let spec = functions()[role("fold").ordinal]
  let proof = shared_fold.val.unwrap()
  (spec.pre, spec.post, proof.safe, proof.term)
}

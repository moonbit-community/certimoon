// Leaf and framing-support helpers: scan_nul (7), gzip_next (27), seed_ring (30).

///|
fn sd_dict_written() -> String {
  "sd_write(sd_write(\{sd_dict_after(sd_xs)},56,\{sd_dict_k}),60,\{sd_dict_pos})"
}

///|
fn sd_dict_frame(xs : String, omit~ : Array[Int32] = []) -> String {
  let cells = [
    "pts(val(\{word("p")}),\{xs})",
    "pts(val(\{word("dict")}),\{sd_bulk_ys})",
    sd_length_cell("dict", sd_dict_len),
  ]
  let parts = []
  for i, el in cells {
    if !omit.contains(i) {
      parts.push(el)
    }
  }
  sd_keep_frame("\{sd_dict_limit} && \{sd_dict_ms}", parts)
}

///|
fn sd_scan_nul_rules() -> Unit raise {
  let b = "(b : Word[8])"
  let bs_ = "(bs : \{bs})"
  let eq = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
    tm(
      "(sd_scan_nul : (\{bs}) -> Num)(NIL) == 0 && " +
      "sd_scan_nul(CONS(\{b},\{bs_})) == (if b == word(0) { 0 } else { SUC(sd_scan_nul(bs)) })",
    ),
  )
  @logic.record("sd_scan_nul", eq, kind="definition")
  let _ = lemma(
    "sd_scan_nul_bound",
    "∀ xs : \{bs}, sd_scan_nul(xs) <= LENGTH(xs) && " +
    "(∀ j : Num, j < sd_scan_nul(xs) → !(EL(j,xs) == word(0))) && " +
    "(sd_scan_nul(xs) < LENGTH(xs) → EL(sd_scan_nul(xs),xs) == word(0))",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([rw([eq, @lists.thm("LENGTH")]), @int.arith_tac]),
        seq([
          rw([eq, @lists.thm("LENGTH")]),
          @tactics.thenl(
            @class.cond_cases_tac,
            @list.List([
              seq([
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
                seq([@tactics.disch_tac, arw([@lists.thm("EL"), @lists.thm("HD")])]),
              ]),
              seq([
                @logic.split_conjs(),
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    @int.asm_arith_tac,
                    @tactics.thenl(
                      @tactics.conj_tac,
                      @list.List([
                        seq([
                          @tactics.x_gen_tac(tm("(j : Num)")),
                          @tactics.thenl(
                            @tactics.struct_cases_tac(
                              @bool.spec(tm("(j : Num)"), @nums.thm("num_CASES")),
                            ),
                            @list.List([
                              arw([@lists.thm("EL"), @lists.thm("HD")]),
                              seq([
                                rw([@lists.thm("EL"), @lists.thm("TL"), @arith.thm("LT_SUC")]),
                                @tactics.disch_tac,
                                @tactics.first_assum(t => @tactics.match_mp_tac(t)),
                                arw([]),
                              ]),
                            ]),
                          ),
                        ]),
                        seq([
                          rw([@lists.thm("EL"), @lists.thm("TL"), @arith.thm("LT_SUC")]),
                          @tactics.disch_tac,
                          @tactics.first_assum(t => @tactics.match_mp_tac(t)),
                          arw([]),
                        ]),
                      ]),
                    ),
                  ]),
                ),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_scan_nul_gzip",
    "∀ n : Num, ∀ xs : \{bs}, ∀ i : Num, i+n <= LENGTH(xs) → " +
    "gzip_nul(n,xs,i) == (if sd_scan_nul(take(n,drop(i,xs))) < n { i+sd_scan_nul(take(n,drop(i,xs)))+1 } else { 0 })",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([rw([thm("gzip_nul"), @wasm.thm("take"), eq, @arith.thm("LT")])]),
        seq([
          strip,
          sd_fact("sd_drop_suc_cons", ["(i : Num)", sd_xs], @int.asm_arith_tac),
          arw([thm("gzip_nul"), @wasm.thm("take"), eq, thm("zbyte")]),
          @tactics.thenl(
            @class.asm_cases_tac(tm("EL((i : Num),\{sd_xs}) == word(0)")),
            @list.List([
              seq([
                arw([@words.thm("VAL_WORD_0")]),
                @int.arith_tac,
              ]),
              seq([
                @logic.have(
                  "!(val(EL((i : Num),\{sd_xs})) == 0)",
                  seq([
                    @tactics.undisch_tac(tm("!(EL((i : Num),\{sd_xs}) == word(0))")),
                    rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
                  ]),
                ),
                arw([]),
                @tactics.first_x_assum(ih => {
                  @tactics.mp_tac(
                    @bool.ispecl(
                      @list.List([tm(sd_xs), tm("(i : Num)+1")]),
                      ih,
                    ),
                  )
                }),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    @int.asm_arith_tac,
                    seq([
                      rw([@arith.thm("ADD1")]),
                      @tactics.disch_then(u => arw([u, @arith.thm("LT_SUC")])),
                      @class.cond_cases_tac,
                      @int.asm_arith_tac,
                    ]),
                  ]),
                ),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_scan_nul_append",
    "∀ xs : \{bs}, ∀ ys : \{bs}, sd_scan_nul(APPEND(xs,ys)) == " +
    "(if sd_scan_nul(xs) < LENGTH(xs) { sd_scan_nul(xs) } else { LENGTH(xs)+sd_scan_nul(ys) })",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([
          gen,
          rw([eq, @lists.thm("APPEND"), @lists.thm("LENGTH"), @arith.thm("ADD_CLAUSES"), @arith.thm("LT")]),
        ]),
        seq([
          gen,
          rw([eq, @lists.thm("APPEND"), @lists.thm("LENGTH")]),
          @tactics.thenl(
            @class.cond_cases_tac,
            @list.List([
              seq([
                @logic.have("0 < SUC(LENGTH((t : \{bs})))", @int.arith_tac),
                arw([]),
              ]),
              seq([
                arw([@arith.thm("LT_SUC")]),
                @class.cond_cases_tac,
                @int.asm_arith_tac,
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )
}

///|
fn sd_scan_nul_contract() -> Contract {
  let chunk = "(chunk : \{bs})"
  exact_contract(
    7,
    ["src", "off", "len", "base"],
    ["chunk : " + bs],
    ["src", "off", "len"],
    ["word(sd_scan_nul(\{chunk}))"],
    region(["pts(val(\{word("base")}),\{chunk})"]),
    region(["pts(val(\{word("base")}),\{chunk})"]),
    req="word_add(\{word("src")},\{word("off")}) == \{word("base")} && LENGTH(\{chunk}) == val(\{word("len")}) && val(\{word("base")})+LENGTH(\{chunk}) <= 4294967296",
    name="scan_nul",
  )
}

///|
fn sd_scan_nul_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let ins = ops(f)
  let chunk = "(chunk : \{bs})"
  let base = word("base")
  let len = word("len")
  let k = "(k : Num)"
  let req = "word_add(\{word("src")},\{word("off")}) == \{base} && LENGTH(\{chunk}) == val(\{len}) && val(\{base})+LENGTH(\{chunk}) <= 4294967296"
  let state = (cond : String) => {
    let regs = [base, word("off"), len, word("word(\{k})")]
    tm(
      "(\{state_lambda} vs == NIL && (∃ k : Num, lc == \{values(regs)} && \{req} && \{k} <= sd_scan_nul(\{chunk}) && (\{cond}) && star(pts(val(\{base}),\{chunk}),(fp : \{rty})(gs,ms),h)))",
    )
  }
  let init = state("val(\{len})-\{k} < val(\{len})+1")
  let inv = state("val(\{len})-\{k} == (r : Num)")
  let dec = state("val(\{len})-\{k} < (r : Num)")
  let done = state("\{k} == sd_scan_nul(\{chunk})")
  let enter = scalar_piece(
    "scan_nul_enter",
    body,
    a[5],
    ins[:4].to_owned(),
    init,
    rws=sd_exp_rws(),
    vcs=[
      seq([
        sd_witness(["0"]),
        arw([thm("st"), @arith.thm("LE_0"), @arith.thm("SUB_0")]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let (vars, triple) = @basics.strip_forall(body)
  let t = parts(triple)
  let loop_body = @bool.list_mk_forall(
    @list.List(vars.to_array() + [tm("(r : Num)")]),
    @basics.list_mk_icomb(
      "sl_triple_g",
      @list.List(
        t[:5].to_owned() +
        [inv, t[6], done, tm("[\{@term_syntax.print_term(dec)},\{@term_syntax.print_term(a[4])}]")],
      ),
    ),
  )
  let zx_zero = lemma(
    "sd_zx8_zero",
    "∀ b : Word[8], ((word_zx(b) : Word[32]) == word(0)) == (b == word(0))",
    seq([
      gen,
      rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_val_zx8"), @words.thm("VAL_WORD_0")]),
    ]),
  )
  let len_bound = @equal.conv_rule(
    @calc_num.num_reduce_conv,
    @simp.rewrite_rule(ths([@words.thm("DIMINDEX_32")]))(
      @bool.ispec(tm(len), @words.thm("VAL_BOUND")),
    ),
  )
  let vc_setup = seq([
    @tactics.assume_tac(len_bound),
    @tactics.strip_assume_tac(at("sd_scan_nul_bound", [chunk])),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ule"), zx_zero]))),
    sd_fact("zval", [k], @int.asm_arith_tac),
    @tactics.first_x_assum(u => {
      if @basics.is_eq(@kernel.concl(u)) &&
        @logic.head_name(@equal.lhs(@kernel.concl(u))) == "val" {
        seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), rw([u])])
      } else {
        @tactics.no_tac
      }
    }),
  ])
  let step = scalar_piece(
    "scan_nul_step",
    loop_body,
    inv,
    @basics.dest_list(parts(ins[4])[1]).to_array(),
    done,
    rws=sd_exp_rws() +
      [
        thm("wasm_bool_zero"),
        thm("val_ule"),
        zx_zero,
        @words.thm("VAL_WORD_0"),
        @words.thm("VAL_WORD_1"),
      ],
    vcs=[
      // exit 1: len <= k => k == sd_scan_nul(chunk)
      seq([
        vc_setup,
        @logic.have("\{k} == sd_scan_nul(\{chunk})", @int.asm_arith_tac),
        arw([@arith.thm("LE_REFL")]),
      ]),
      // load8_u bounds
      seq([vc_setup, @int.asm_arith_tac]),
      // exit 2: EL(k, chunk) == 0 => k == sd_scan_nul(chunk)
      seq([
        vc_setup,
        @logic.have(
          "\{k} == sd_scan_nul(\{chunk})",
          seq([
            @tactics.thenl(
              @class.asm_cases_tac(tm("\{k} < sd_scan_nul(\{chunk})")),
              @list.List([
                seq([
                  @tactics.first_x_assum(u => {
                    if @basics.is_forall(@kernel.concl(u)) {
                      @tactics.mp_tac(@bool.spec(tm(k), u))
                    } else {
                      @tactics.no_tac
                    }
                  }),
                  arw([]),
                ]),
                @int.asm_arith_tac,
              ]),
            ),
          ]),
        ),
        arw([@arith.thm("LE_REFL")]),
      ]),
      // continue: k + 1 <= sd_scan_nul(chunk) and rank decreases
      seq([
        vc_setup,
        @logic.have(
          "\{k} < sd_scan_nul(\{chunk})",
          seq([
            @tactics.thenl(
              @class.asm_cases_tac(tm("\{k} == sd_scan_nul(\{chunk})")),
              @list.List([
                seq([
                  @tactics.first_x_assum(u => {
                    if @basics.is_imp(@kernel.concl(u)) {
                      @tactics.mp_tac(u)
                    } else {
                      @tactics.no_tac
                    }
                  }),
                  @tactics.thenl(
                    @tactics.ants_tac,
                    @list.List([
                      @int.asm_arith_tac,
                      seq([@tactics.disch_tac, @meson.asm_meson_tac(ths([]))]),
                    ]),
                  ),
                ]),
                @int.asm_arith_tac,
              ]),
            ),
          ]),
        ),
        sd_witness(["\{k}+1"]),
        arw([@equal.gsym(@words.thm("WORD_ADD"))]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let rank_tac = seq([
    strip,
    arw([]),
    sd_witness(["val(\{len})-\{k}"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([sd_witness([k]), arw([])]),
      ]),
    ),
  ])
  let loop_ = step.ranked(
    "sd_scan_nul_loop",
    "r",
    "val(\{len})",
    @term_syntax.print_term(init),
    rank_tac,
    rank_tac,
  )
  let finish = scalar_piece(
    "scan_nul_ret",
    body,
    done,
    ins[5:].to_owned(),
    a[7],
    rws=sd_exp_rws(),
    vcs=[arw([thm("st"), @lists.thm("APPEND")])],
  )
  ctx.finish(f, enter.then_(loop_).then_(finish))
}

///|
fn sd_gzip_next_rules() -> Unit raise {
  let flg = word("flags")
  let after = word("after")
  let has = (bit : Int32) => "!(word_and(\{flg},word(\{bit})) == word(0))"
  let lt = (k : Int32) => "word_ilt(\{after},word(\{k}))"
  def(
    "sd_gzip_next",
    "sd_gzip_next(\{flg},\{after}) == (" +
    "if \{has(4)} && \{lt(16)} { (word(16) : Word[32]) } " +
    "else if \{has(8)} && \{lt(18)} { word(18) } " +
    "else if \{has(16)} && \{lt(19)} { word(19) } " +
    "else if \{has(2)} && \{lt(20)} { word(20) } " +
    "else { word(2) })",
  )
}

///|
fn sd_gzip_next_contract() -> Contract {
  exact_contract(
    27,
    ["flags", "after"],
    [],
    ["flags", "after"],
    ["sd_gzip_next(\{word("flags")},\{word("after")})"],
    "(fp : \{rty})",
    "(fp : \{rty})",
    name="gzip_next",
  )
}

///|
fn sd_gzip_next_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let ins = ops(f)
  let flg = word("flags")
  let after = word("after")
  let regs = [flg, after]
  let sel_zero = lemma(
    "sd_select_zero",
    "∀ b : Bool, ∀ w : Word[32], " +
    "((if !b { word(0) } else { w }) == word(0)) == !(!(w == word(0)) && b)",
    seq([
      gen,
      @class.bool_cases_tac(tm("(b : Bool)")),
      rw([]),
      @tactics.conv_tac(@class.taut),
    ]),
  )
  let not_not = @class.taut(tm("∀ p : Bool, !(!p) == p"))
  let conds = [
    "!(word_and(\{flg},word(4)) == word(0)) && word_ilt(\{after},word(16))",
    "!(word_and(\{flg},word(8)) == word(0)) && word_ilt(\{after},word(18))",
    "!(word_and(\{flg},word(16)) == word(0)) && word_ilt(\{after},word(19))",
    "!(word_and(\{flg},word(2)) == word(0)) && word_ilt(\{after},word(20))",
  ]
  let stage = (k : Int32) => {
    if k == 0 {
      a[5]
    } else {
      let negs = conds[:k].to_owned().map(c => "!(\{c})").join(" && ")
      let mem = sd_keep_frame(negs, [])
      sd_exp_view(regs, [], mem)
    }
  }
  let rws = sd_exp_rws() + [thm("wasm_bool_zero")]
  let ret_vc = seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([sel_zero, not_not]))),
    @tactics.exists_tac(tm("(NIL : List[Value])")),
    arw([@lists.thm("APPEND"), thm("sd_gzip_next")]),
  ])
  let fall_vc = seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([sel_zero, not_not]))),
    arw([]),
  ])
  let mut run = scalar_piece(
    "gzip_next_0",
    body,
    stage(0),
    ins[0:9].to_owned(),
    stage(1),
    rws~,
    vcs=[ret_vc, fall_vc],
  )
  for k in 1..<4 {
    let step = scalar_piece(
      "gzip_next_\{k}",
      body,
      stage(k),
      ins[9 * k:9 * k + 9].to_owned(),
      stage(k + 1),
      rws~,
      vcs=[ret_vc, fall_vc],
    )
    run = run.then_(step)
  }
  let end_ = scalar_piece(
    "gzip_next_end",
    body,
    stage(4),
    ins[36:].to_owned(),
    a[7],
    rws~,
    vcs=[arw([thm("sd_gzip_next")])],
  )
  ctx.finish(f, run.then_(end_))
}

///|
fn sd_seed_ring_contract() -> Contract {
  exact_contract(
    30,
    ["p", "dict"],
    ["xs : " + bs, "ys : " + bs],
    ["p", "dict"],
    [],
    sd_dict_frame(sd_xs),
    sd_dict_frame(sd_dict_written()),
    name="seed_ring",
  )
}

///|
fn sd_seed_ring_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let orig = tm(f.goal())
  let body = arbitrary_labels(orig)
  let a = parts(@basics.strip_forall(body).1)
  let ins = ops(f)
  let regs = [word("p"), word("dict"), word("word(0)"), word("word(0)")]
  let memory = sd_dict_frame(sd_xs)
  let take = ctx.call(
    body,
    "length",
    [word("dict"), sd_dict_len, sd_dict_frame(sd_xs, omit=[2])],
    regs,
  )
  let rules = sd_exp_rws() +
    [8192, 56, 60].map(i => {
      @words.word_reduce_conv(tm("val((word(\{i}) : Word[32]))"))
    })
  let first = scalar_piece(
    "seed_ring_args",
    body,
    a[5],
    ins[:1].to_owned(),
    take.entry(),
    rws=rules,
  ).then_(take)
  regs[3] = sd_dict_len
  let empty = sd_exp_view(regs, [], memory)
  let op = ins[5]
  let yes = scalar_piece(
    "seed_ring_long",
    body,
    empty,
    sd_arms(op, 1),
    sd_exp_view(regs, ["word(32768)"], memory),
    rws=rules,
  )
  let no = scalar_piece(
    "seed_ring_short",
    body,
    empty,
    sd_arms(op, 2),
    sd_exp_view(regs, [sd_dict_len], memory),
    rws=rules,
  )
  let check = branch(
    op,
    sd_dict_test,
    yes,
    no,
    sd_exp_view(regs, [sd_dict_k], memory),
  )
  let choose = scalar_piece(
    "seed_ring_compare",
    body,
    first.exit_(),
    ins[2:5].to_owned(),
    check.entry(),
    rws=rules,
  ).then_(check)
  regs[2] = sd_dict_k
  let copy = ctx.call(
    body,
    "copy_slice_entry",
    sd_dict_args + [sd_xs, sd_bulk_ys, sd_dict_frame(sd_xs, omit=[0, 1])],
    regs,
  )
  let bounds = seq([
    sd_fact(
      "sd_dict_bounds",
      [word("p"), word("dict"), sd_xs, sd_bulk_ys, "(ms : Num)"],
      arw([]),
    ),
    arw([]),
    @int.asm_arith_tac,
  ])
  let load = scalar_piece(
    "seed_ring_copy",
    body,
    choose.exit_(),
    ins[6:14].to_owned(),
    copy.entry(),
    rws=rules,
    vcs=[bounds],
  ).then_(copy)
  let fr = sd_dict_frame(sd_xs, omit=[0])
  let updated = sd_dict_after(sd_xs)
  let put = ctx.call(
    body,
    "write_at",
    [word("p"), word("word(56)"), sd_dict_k, updated, fr],
    regs,
  )
  let n = seq([
    sd_fact("sd_dict_written", [sd_xs, sd_bulk_ys], arw([])),
    @int.asm_arith_tac,
  ])
  let count = scalar_piece(
    "seed_ring_hist",
    body,
    load.exit_(),
    ins[15:18].to_owned(),
    put.entry(),
    rws=rules,
    vcs=[n],
  ).then_(put)
  let pos = ctx.call(
    body,
    "write_at",
    [
      word("p"),
      word("word(60)"),
      word(sd_dict_pos),
      "sd_write(\{updated},56,\{sd_dict_k})",
      fr,
    ],
    regs,
  )
  let at_ = seq([
    sd_fact("sd_dict_written", [sd_xs, sd_bulk_ys], arw([])),
    sd_fact("sd_write_view", [updated, "56", sd_dict_k], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let index = scalar_piece(
    "seed_ring_pos",
    body,
    count.exit_(),
    ins[19:24].to_owned(),
    pos.entry(),
    rws=rules,
    vcs=[at_],
  ).then_(pos)
  let finish = scalar_piece(
    "seed_ring_return",
    body,
    index.exit_(),
    [],
    a[7],
    rws=rules,
  )
  let run = first.then_(choose).then_(load).then_(count).then_(index).then_(finish)
  let labels = parts(@basics.strip_forall(orig).1)[8]
  let safe = @kernel.inst_rule(@list.List([(labels, a[8])]), run.safe)
  ctx.finish(f, { ..run, safe, })
}

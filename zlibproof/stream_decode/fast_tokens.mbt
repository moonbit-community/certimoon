// Verified fast-path dispatcher (`fast_tokens`, func 25) and its integration
// into `raw_body`'s `phase == TOKENS` branch (`sd_token_fast_pass`).

///|
let sd_ft_all_names : Array[String] = [
  "c0", "c4", "c40", "c44", "c48", "c52", "c56", "c60", "c68", "c76", "c108",
]

///|
fn sd_ft_mem(
  cs : Array[String],
  ring : String,
  buf : String,
  llroot : String,
  droot : String,
  omit~ : Array[Int32] = [],
) -> String {
  let parts_ = []
  if !omit.contains(0) {
    parts_.push("pts(val(word_add(\{word("p")},word(0))),serialise_i32(\{word(cs[0])}))")
  }
  if !omit.contains(4) {
    parts_.push("pts(val(word_add(\{word("p")},word(4))),serialise_i32(\{word(cs[1])}))")
  }
  if !omit.contains(68) {
    parts_.push("pts(val(word_add(\{word("p")},word(68))),serialise_i32(\{word(cs[8])}))")
  }
  if !omit.contains(76) {
    parts_.push("pts(val(word_add(\{word("p")},word(76))),serialise_i32(\{word(cs[9])}))")
  }
  if !omit.contains(108) {
    parts_.push("pts(val(word_add(\{word("p")},word(108))),serialise_i32(\{word(cs[10])}))")
  }
  parts_.push(
    "sd_ft_rest(\{word("p")},\{word("src")},\{word("i")},\{word("dst")},\{word("off")}," +
    "\{word(cs[2])},\{word(cs[3])},\{word(cs[4])},\{word(cs[5])},\{word(cs[6])},\{word(cs[7])}," +
    "(input : \{bs}),\{llroot},\{droot},\{sd_lrows},\{sd_drows},\{ring},\{buf})",
  )
  region(parts_)
}

///|
fn sd_ft_mid_mem(
  cs : Array[String],
  ring : String,
  buf : String,
  llroot : String,
  droot : String,
  omit~ : Array[Int32] = [],
) -> String {
  let parts_ = [
    "sd_fl_cells_only(\{word("p")},\{word(cs[0])},\{word(cs[1])},\{word(cs[2])},\{word(cs[3])},\{word(cs[4])},\{word(cs[5])},\{word(cs[6])},\{word(cs[7])})",
    "sd_ft_chk(\{word("p")},\{word(cs[8])},\{word(cs[9])},\{word(cs[10])})",
  ]
  if !omit.contains(2048) {
    parts_.push("pts(val(\{sd_fl_llroot}),\{llroot})")
  }
  if !omit.contains(3072) {
    parts_.push("pts(val(\{sd_fl_droot}),\{droot})")
  }
  if !omit.contains(4096) {
    parts_.push("pts(val(word_add(\{word("p")},word(4096))),\{sd_lrows})")
  }
  if !omit.contains(5120) {
    parts_.push("pts(val(word_add(\{word("p")},word(5120))),\{sd_drows})")
  }
  parts_.push(
    "sd_ft_io(\{word("p")},\{word("src")},\{word("i")},\{word("dst")},\{word("off")},(input : \{bs}),\{ring},\{buf})",
  )
  region(parts_)
}

///|
let sd_ft_clean = "(\{word("c108")} == word(0) && \{word("c68")} == word(0) && \{word("c76")} == word(0))"

///|
let sd_ft_guard : String = "val(\{word("c0")}) <= val(\{word("n")}) && val(\{word("c4")}) <= val(\{word("cap")}) && " +
  "val(\{word("c52")}) < 8 && val(\{word("c56")}) <= 32768 && val(\{word("c60")}) < 32768 && val(\{word("c44")}) <= 32768 && " +
  "LENGTH((input : \{bs})) == val(n) && LENGTH((buf : \{bs})) == val(cap) && " +
  "LENGTH((llroot : \{bs})) == 1024 && LENGTH((droot : \{bs})) == 128 && " +
  "LENGTH(\{sd_lrows}) == 768 && LENGTH(\{sd_drows}) == 256 && LENGTH((ring : \{bs})) == 32768 && " +
  "val(\{word("p")})+40960 <= 4294967296 && val(\{word("src")})+val(\{word("i")})+val(n) <= 4294967296 && " +
  "val(\{word("dst")})+val(\{word("off")})+val(cap) <= 4294967296 && " +
  "LENGTH((ll : \{sd_ns})) <= 288 && LENGTH((dd : \{sd_ns})) <= 32 && " +
  "sd_alphabet(ll,15) && sd_alphabet(dd,15) && " +
  "sd_canonical(\{sd_lrows},0,ll,15) && sd_canonical(\{sd_drows},0,dd,15) && " +
  "(\{sd_ft_clean} → (q0 : Num)+val(c52) == 8*(LENGTH((base : \{bs}))+val(c0)) && " +
  "val(\{word("c48")}) == le_bits(APPEND(base,input),q0,val(c52)))"

///|
fn sd_fast_tokens_contract() -> Contract {
  let vars = (sd_fl_params + sd_ft_all_names).map(v => v + " : Word[32]") +
    [
      "base : " + bs,
      "input : " + bs,
      "buf : " + bs,
      "llroot : " + bs,
      "droot : " + bs,
      "left : " + bs,
      "right : " + bs,
      "ring : " + bs,
      "ll : " + sd_ns,
      "dd : " + sd_ns,
      "q0 : Num",
      "fp : " + rty,
    ]
  let pre = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "args == \{values(sd_fl_params)} && (\{sd_ft_guard}) && " +
    "(\{sd_ft_mem(sd_ft_all_names, "(ring : \{bs})", "(buf : \{bs})", "(llroot : \{bs})", "(droot : \{bs})")})(gs,ms,h)"
  let cs1 = [
    "u1", "o1", "word_add(c40,word_sub(o1,c4))", "c44", "h1", "n1", "hi1", "p1",
    "c68", "c76", "c108",
  ]
  let zero = "(args == \{values(["word(0)"])} && " +
    "(\{sd_ft_mem(sd_ft_all_names, "(ring : \{bs})", "(buf : \{bs})", "(llroot1 : \{bs})", "(droot1 : \{bs})")})(gs,ms,h))"
  let one = "(args == \{values(["word(1)"])} && \{sd_ft_clean} && " +
    "(∃ k : Num, ∃ u1 : Word[32], ∃ o1 : Word[32], ∃ h1 : Word[32], ∃ n1 : Word[32], ∃ hi1 : Word[32], ∃ p1 : Word[32], ∃ q1 : Num, ∃ r1 : \{bs}, ∃ b1 : \{bs}, " +
    "0 < k && val(c0) <= val(u1) && val(u1) <= val(n) && val(c4) < val(o1) && val(o1) <= val(cap) && " +
    "val(n1) < 8 && val(hi1) <= 32768 && val(p1) < 32768 && (q0 : Num) < q1 && " +
    "q1+val(n1) == 8*(LENGTH((base : \{bs}))+val(u1)) && val(h1) == le_bits(APPEND(base,input),q1,val(n1)) && " +
    "sd_fast_trace(k,(ll : \{sd_ns}),(dd : \{sd_ns}),APPEND(base,input),val(c44),q0,val(c56),val(c60),val(c4),(ring : \{bs}),(buf : \{bs}),q1,val(hi1),val(p1),val(o1),r1,b1) && " +
    "(\{sd_ft_mem(cs1, "r1", "b1", "(llroot1 : \{bs})", "(droot1 : \{bs})")})(gs,ms,h)))"
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "∃ llroot1 : \{bs}, ∃ droot1 : \{bs}, LENGTH(llroot1) == 1024 && LENGTH(droot1) == 128 && ((\{zero}) || (\{one}))"
  { name: "fast_tokens", index: 25, vars, pre, post }
}

///|
fn sd_fast_tokens_body(
  ctx : Calls,
  f : Contract,
  fast_loop : Contract,
) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let ins = ops(f)
  let regs = sd_fl_params
  let mem = (
    fact : String,
    llroot : String,
    droot : String,
  ) => {
    let g = if fact == "true" {
      "(\{sd_ft_guard})"
    } else {
      "(\{sd_ft_guard}) && (\{fact})"
    }
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => \{g} && " +
    "(\{sd_ft_mem(sd_ft_all_names, "(ring : \{bs})", "(buf : \{bs})", llroot, droot)})(gs,ms,h)"
  }
  let view = (stack : Array[String], fact : String, llroot : String, droot : String) => {
    tm("st(\{values(stack)},\{values(regs)},\{mem(fact, llroot, droot)})")
  }
  let ll0 = "(llroot : \{bs})"
  let dd0 = "(droot : \{bs})"
  let star_frame_pure = @tactics.prove(
    tm("∀ c : Bool, ∀ q : \{@logic.hprop}, ∀ r : \{@logic.hprop}, star(r,(h1 : \{heap}) => c && q(h1)) == ((h : \{heap}) => c && star(r,q,h))"),
    rw([@class.thm("FUN_EQ_THM"), thm("star_pure_r")]),
  )
  let ft_rws = [
    thm("wasm_bool_zero"),
    thm("val_add_nowrap"),
    thm("val_sub_nowrap"),
    star_frame_pure,
    thm("star_pure_r"),
    @words.thm("WORD_VAL"),
    @words.thm("VAL_WORD_0"),
  ]
  let arm_body = arbitrary_labels(body)
  let inst_labs = (p : Piece) => {
    let lv = tm("(labs : List[\{@logic.sassn}])")
    { safe: normal(@kernel.inst_rule(@list.List([(a[8], lv)]), p.safe)), term: p.term }
  }
  let read_cell = (ctx_b : @kernel.Term, off : Int32, name : String, fact : String, prefix : Array[String]) => {
    let fr = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{sd_ft_guard}) && (\{fact}) && " +
      "(\{sd_ft_mem(sd_ft_all_names, "(ring : \{bs})", "(buf : \{bs})", ll0, dd0, omit=[off])})(gs,ms,h)"
    ctx.call(ctx_b, "read", [word("p"), word("word(\{off})"), word(name), fr], regs, prefix~)
  }
  // 1. Check c108 != 0 || c68 != 0 || c76 != 0 -> return 0
  let r108 = read_cell(body, 108, "c108", "true", [])
  let ft_subst_clean = seq([
    @tactics.try_tac(@logic.subst_only("c108")),
    @tactics.try_tac(@logic.subst_only("c68")),
    @tactics.try_tac(@logic.subst_only("c76")),
  ])
  let ft_star_vc = seq([ft_subst_clean, arw([])])
  let if_clean_outer = ins[3]
  let if_clean_inner = sd_arms(if_clean_outer, 2)[3]
  let inner_flag = "(if \{word("c68")} == word(0) { \{word("c76")} } else { word(1) })"
  let clean_flag = "(if \{word("c108")} == word(0) { \{inner_flag} } else { word(1) })"
  let r68 = read_cell(arm_body, 68, "c68", "\{word("c108")} == word(0)", [])
  let r76 = read_cell(arm_body, 76, "c76", "\{word("c108")} == word(0) && \{word("c68")} == word(0)", [])
  let inner_yes = scalar_piece(
    "ft_c68_nz",
    arm_body,
    view([], "\{word("c108")} == word(0) && !(\{word("c68")} == word(0))", ll0, dd0),
    sd_arms(if_clean_inner, 1),
    view([inner_flag], "\{word("c108")} == word(0)", ll0, dd0),
    rws=ft_rws,
    vcs=[seq([ft_subst_clean, arw([])])],
  )
  let inner_no = scalar_piece(
    "ft_r76",
    arm_body,
    view([], "\{word("c108")} == word(0) && \{word("c68")} == word(0)", ll0, dd0),
    sd_arms(if_clean_inner, 2)[:2].to_owned(),
    r76.entry(),
    rws=ft_rws,
    vcs=[ft_star_vc],
  ).then_(r76).then_(
    scalar_piece(
      "ft_r76_post",
      arm_body,
      r76.exit_(),
      [],
      view([inner_flag], "\{word("c108")} == word(0)", ll0, dd0),
      rws=ft_rws,
      vcs=[ft_star_vc],
    ),
  )
  let inner_br = sd_fr_branch(
    if_clean_inner,
    "c68",
    inner_yes,
    inner_no,
    view([], "\{word("c108")} == word(0)", ll0, dd0),
  )
  let outer_yes = scalar_piece(
    "ft_c108_nz",
    arm_body,
    view([], "!(\{word("c108")} == word(0))", ll0, dd0),
    sd_arms(if_clean_outer, 1),
    view([clean_flag], "true", ll0, dd0),
    rws=ft_rws,
    vcs=[arw([])],
  )
  let outer_no = scalar_piece(
    "ft_r68",
    arm_body,
    view([], "\{word("c108")} == word(0)", ll0, dd0),
    sd_arms(if_clean_outer, 2)[:2].to_owned(),
    r68.entry(),
    rws=ft_rws,
    vcs=[ft_star_vc],
  ).then_(r68).then_(
    scalar_piece(
      "ft_r68_post",
      arm_body,
      r68.exit_(),
      [],
      inner_br.entry(),
      rws=ft_rws,
      vcs=[ft_star_vc],
    ),
  ).then_(inner_br).then_(
    scalar_piece(
      "ft_outer_no_post",
      arm_body,
      inner_br.exit_(),
      [],
      view([clean_flag], "true", ll0, dd0),
      rws=ft_rws,
      vcs=[seq([ft_subst_clean, arw([])])],
    ),
  )
  let clean_br = inst_labs(
    sd_fr_branch(
      if_clean_outer,
      "c108",
      outer_yes,
      outer_no,
      view([], "true", ll0, dd0),
    ),
  )
  let p0 = scalar_piece("ft_r108", body, a[5], ins[:2].to_owned(), r108.entry(), rws=ft_rws)
    .then_(r108)
    .then_(scalar_piece("ft_r108_post", body, r108.exit_(), [], clean_br.entry(), rws=ft_rws))
  let ret_zero_clean = scalar_piece(
    "ft_ret0_a",
    arm_body,
    view([], "!(\{clean_flag} == word(0))", ll0, dd0),
    sd_arms(ins[4], 1),
    view([], sd_ft_clean, ll0, dd0),
    rws=ft_rws,
    vcs=[
      seq([
        sd_witness(["(NIL : List[Value])", "[V_num(ConstInt32(word(0)))]"]),
        rw([@lists.thm("APPEND")]),
        sd_witness([ll0, dd0]),
        arw([]),
        @tactics.disj1_tac,
        arw([]),
      ]),
    ],
  )
  let keep_clean = scalar_piece(
    "ft_keep_a",
    arm_body,
    view([], "\{clean_flag} == word(0)", ll0, dd0),
    sd_arms(ins[4], 2),
    view([], sd_ft_clean, ll0, dd0),
    rws=ft_rws,
    vcs=[
      seq([
        @tactics.undisch_tac(tm("\{clean_flag} == word(0)")),
        @class.cond_cases_tac,
        @tactics.try_tac(@logic.solve(seq([rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_1"), @words.thm("VAL_WORD_0")]), @int.asm_arith_tac]))),
        @class.cond_cases_tac,
        @tactics.try_tac(@logic.solve(seq([rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_1"), @words.thm("VAL_WORD_0")]), @int.asm_arith_tac]))),
        @tactics.disch_tac,
        arw([]),
      ]),
    ],
  )
  let b4 = inst_labs(sd_fr_branch(ins[4], clean_flag, ret_zero_clean, keep_clean, view([], "true", ll0, dd0)))
  let p_clean = p0.then_(clean_br).then_(b4)
  // 2. Check n - c0 < 16 || cap - c4 < 258 -> return 0
  let r0 = read_cell(body, 0, "c0", sd_ft_clean, ["n"])
  let p_r0 = scalar_piece(
    "ft_r0",
    body,
    view([], sd_ft_clean, ll0, dd0),
    ins[5:8].to_owned(),
    r0.entry(),
    rws=ft_rws,
    vcs=[ft_star_vc],
  ).then_(r0)
  let src_short = "wasm_bool(word_ult(word_sub(\{word("n")},\{word("c0")}),word(16)))"
  let dst_short = "wasm_bool(word_ult(word_sub(\{word("cap")},\{word("c4")}),word(258)))"
  let short_flag = "(if \{src_short} == word(0) { \{dst_short} } else { word(1) })"
  let p_src_cmp = scalar_piece(
    "ft_src_cmp",
    body,
    r0.exit_(),
    ins[9:12].to_owned(),
    view([src_short], sd_ft_clean, ll0, dd0),
    rws=ft_rws,
    vcs=[ft_star_vc],
  )
  let r4 = read_cell(arm_body, 4, "c4", "\{sd_ft_clean} && \{src_short} == word(0)", ["cap"])
  let short_yes = scalar_piece(
    "ft_short_src",
    arm_body,
    view([], "\{sd_ft_clean} && !(\{src_short} == word(0))", ll0, dd0),
    sd_arms(ins[12], 1),
    view([short_flag], sd_ft_clean, ll0, dd0),
    rws=ft_rws,
    vcs=[seq([ft_subst_clean, arw([])])],
  )
  let short_no = scalar_piece(
    "ft_r4",
    arm_body,
    view([], "\{sd_ft_clean} && \{src_short} == word(0)", ll0, dd0),
    sd_arms(ins[12], 2)[:3].to_owned(),
    r4.entry(),
    rws=ft_rws,
    vcs=[ft_star_vc],
  ).then_(r4).then_(
    scalar_piece(
      "ft_dst_cmp",
      arm_body,
      r4.exit_(),
      sd_arms(ins[12], 2)[4:].to_owned(),
      view([short_flag], sd_ft_clean, ll0, dd0),
      rws=ft_rws,
      vcs=[ft_star_vc],
    ),
  )
  let short_br = inst_labs(
    sd_fr_branch(
      ins[12],
      src_short,
      short_yes,
      short_no,
      view([], sd_ft_clean, ll0, dd0),
    ),
  )
  let ret_zero_short = scalar_piece(
    "ft_ret0_b",
    arm_body,
    view([], "\{sd_ft_clean} && !(\{short_flag} == word(0))", ll0, dd0),
    sd_arms(ins[13], 1),
    view([], sd_ft_clean, ll0, dd0),
    rws=ft_rws,
    vcs=[
      seq([
        ft_subst_clean,
        sd_witness(["(NIL : List[Value])", "[V_num(ConstInt32(word(0)))]"]),
        rw([@lists.thm("APPEND")]),
        sd_witness([ll0, dd0]),
        arw([]),
        @tactics.disj1_tac,
        arw([]),
      ]),
    ],
  )
  let keep_short = scalar_piece(
    "ft_keep_b",
    arm_body,
    view([], "\{sd_ft_clean} && \{short_flag} == word(0)", ll0, dd0),
    sd_arms(ins[13], 2),
    view([], sd_ft_clean, ll0, dd0),
    rws=ft_rws,
  )
  let p_headroom = p_clean.then_(p_r0).then_(p_src_cmp).then_(short_br).then_(
    inst_labs(sd_fr_branch(ins[13], short_flag, ret_zero_short, keep_short, view([], sd_ft_clean, ll0, dd0))),
  )
  // 3. Call fast_root_entry(p, 2048, 4096, 9) -> llroot1; call fast_root_entry(p, 3072, 5120, 6) -> droot1; call fast_loop -> post!
  let mid_view = (fact : String, llroot : String, droot : String) => {
    tm("st(NIL,\{values(regs)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{sd_ft_guard}) && (\{fact}) && (\{sd_ft_mid_mem(sd_ft_all_names, "(ring : \{bs})", "(buf : \{bs})", llroot, droot)})(gs,ms,h))")
  }
  let p_swap_in = scalar_piece(
    "ft_swap_in",
    body,
    view([], sd_ft_clean, ll0, dd0),
    [],
    mid_view(sd_ft_clean, ll0, dd0),
    rws=ft_rws,
    vcs=[
      seq([
        ft_subst_clean,
        sd_fact(
          "sd_ft_phase_swap",
          [
            word("p"), word("src"), word("i"), word("dst"), word("off"),
            word("c0"), word("c4"), word("c40"), word("c44"), word("c48"), word("c52"), word("c56"), word("c60"),
            word("word(0)"), word("word(0)"), word("word(0)"),
            "(input : \{bs})", ll0, dd0, sd_lrows, sd_drows, "(ring : \{bs})", "(buf : \{bs})",
            "(fp : \{rty})", "(gs : List[Value])", "(ms : Num)",
          ],
          @int.asm_arith_tac,
        ),
        @tactics.first_assum(eq_t => {
          guard @basics.is_eq(@kernel.concl(eq_t)) && @logic.show(@kernel.concl(eq_t)).contains("sd_ft_rest") else { return @tactics.no_tac }
          let eq2 = @simp.rewrite_rule(ths(sd_stars()))(eq_t)
          @tactics.first_assum(h_star => {
            guard @logic.head_name(@kernel.concl(h_star)) == "star" else { return @tactics.no_tac }
            let h2 = @simp.rewrite_rule(ths([eq2] + sd_stars()))(h_star)
            seq([rw(sd_stars()), @tactics.accept_tac(h2)])
          })
        }),
      ]),
    ],
  )
  let fr_ll_frame = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{sd_ft_guard}) && \{sd_ft_clean} && " +
    "(\{sd_ft_mid_mem(sd_ft_all_names, "(ring : \{bs})", "(buf : \{bs})", ll0, dd0, omit=[2048, 4096])})(gs,ms,h)"
  let call_ll = ctx.call(
    body,
    "fast_root_entry",
    [word("p"), word("word(2048)"), word("word(4096)"), word("word(9)"), ll0, sd_lrows, "(ll : \{sd_ns})", fr_ll_frame],
    regs,
  )
  let ft_root_vc = seq([
    ft_subst_clean,
    @tactics.repeat_tac(@tactics.conj_tac),
    (g) => {
      if @logic.head_name(g.1) == "star" {
        arw([])(g)
      } else {
        seq([
          @tactics.conv_tac(@words.word_reduce_conv),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @int.asm_arith_tac,
        ])(g)
      }
    },
  ])
  let p_ll = p_swap_in.then_(
    scalar_piece(
      "ft_ll_args",
      body,
      mid_view(sd_ft_clean, ll0, dd0),
      ins[14:18].to_owned(),
      call_ll.entry(),
      rws=ft_rws,
      vcs=[ft_root_vc],
    ),
  ).then_(call_ll)
  // Now call fast_root_entry(p, 3072, 5120, 6) with existential llroot1 hidden via hide_vars!
  let ll1 = "(llroot1 : \{bs})"
  let dd1 = "(droot1 : \{bs})"
  let after_ll_body = @bool.list_mk_forall(
    @list.List(@basics.strip_forall(body).0.to_array() + [tm(ll1)]),
    @basics.strip_forall(body).1,
  )
  let fr_dd_frame = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{sd_ft_guard}) && \{sd_ft_clean} && " +
    "sd_root_valid(\{ll1},(ll : \{sd_ns}),9) && " +
    "(\{sd_ft_mid_mem(sd_ft_all_names, "(ring : \{bs})", "(buf : \{bs})", ll1, dd0, omit=[3072, 5120])})(gs,ms,h)"
  let call_dd = ctx.call(
    after_ll_body,
    "fast_root_entry",
    [word("p"), word("word(3072)"), word("word(5120)"), word("word(6)"), dd0, sd_drows, "(dd : \{sd_ns})", fr_dd_frame],
    regs,
  )
  let p_dd_raw = scalar_piece(
    "ft_dd_args",
    after_ll_body,
    mid_view("\{sd_ft_clean} && sd_root_valid(\{ll1},(ll : \{sd_ns}),9)", ll1, dd0),
    ins[19:23].to_owned(),
    call_dd.entry(),
    rws=ft_rws,
    vcs=[ft_root_vc],
  ).then_(call_dd)
  // Now call fast_loop with both llroot1 and droot1 in scope, then hide droot1, then hide llroot1!
  let after_dd_body = @bool.list_mk_forall(
    @list.List(@basics.strip_forall(after_ll_body).0.to_array() + [tm(dd1)]),
    @basics.strip_forall(after_ll_body).1,
  )
  let fl_frame_reg = region([
    "sd_ft_chk(\{word("p")},\{word("c68")},\{word("c76")},\{word("c108")})",
    "pts(val(word_add(\{word("p")},word(4096))),\{sd_lrows})",
    "pts(val(word_add(\{word("p")},word(5120))),\{sd_drows})",
  ])
  let fl_frame = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{sd_ft_guard}) && \{sd_ft_clean} && " +
    "sd_root_valid(\{ll1},(ll : \{sd_ns}),9) && sd_root_valid(\{dd1},(dd : \{sd_ns}),6) && " +
    "(\{fl_frame_reg})(gs,ms,h)"
  let fl_args = (sd_fl_params + sd_fl_cnames).map(word) +
    [
      "(base : \{bs})", "(input : \{bs})", "(buf : \{bs})", ll1, dd1, "(ring : \{bs})",
      "(ll : \{sd_ns})", "(dd : \{sd_ns})", "(q0 : Num)", fl_frame,
    ]
  let call_fl = ctx.call(after_dd_body, fast_loop.name, fl_args, regs)
  let ft_len_roots = @logic.have(
    "LENGTH(\{ll1}) == 1024 && LENGTH(\{dd1}) == 128",
    seq([
      @tactics.undisch_tac(tm("sd_root_valid(\{ll1},(ll : \{sd_ns}),9)")),
      @tactics.undisch_tac(tm("sd_root_valid(\{dd1},(dd : \{sd_ns}),6)")),
      rw([thm("sd_root_valid")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      strip,
      arw([]),
    ]),
  )
  let ft_close_h = (c0v : String, c4v : String, c40v : String, c48v : String, c52v : String, c56v : String, c60v : String, rv : String, bv : String) => seq([
    sd_fact(
      "sd_ft_phase_swap",
      [
        word("p"), word("src"), word("i"), word("dst"), word("off"),
        c0v, c4v, c40v, word("c44"), c48v, c52v, c56v, c60v,
        word("word(0)"), word("word(0)"), word("word(0)"),
        "(input : \{bs})", ll1, dd1, sd_lrows, sd_drows, rv, bv,
        "(fp : \{rty})", "(gs : List[Value])", "(ms : Num)",
      ],
      @int.asm_arith_tac,
    ),
    @tactics.first_assum(eq_t => {
      guard @basics.is_eq(@kernel.concl(eq_t)) && @logic.show(@kernel.concl(eq_t)).contains("sd_ft_rest") else { return @tactics.no_tac }
      let eq2 = @simp.rewrite_rule(ths([thm("sd_ft_io")] + sd_stars()))(eq_t)
      seq([
        rw(sd_stars()),
        rw([eq2]),
        @tactics.first_assum(h_star => {
          guard @logic.head_name(@kernel.concl(h_star)) == "star" else { return @tactics.no_tac }
          @tactics.accept_tac(@simp.rewrite_rule(ths(sd_stars()))(h_star))
        }),
      ])
    }),
  ])
  let p_fl_raw = scalar_piece(
    "ft_fl_args",
    after_dd_body,
    mid_view("\{sd_ft_clean} && sd_root_valid(\{ll1},(ll : \{sd_ns}),9) && sd_root_valid(\{dd1},(dd : \{sd_ns}),6)", ll1, dd1),
    ins[24:31].to_owned(),
    call_fl.entry(),
    rws=ft_rws + [thm("sd_ft_io")],
    vcs=[
      seq([
        ft_subst_clean,
        @tactics.repeat_tac(@tactics.conj_tac),
        (g) => {
          if @logic.head_name(g.1) == "star" {
            arw([thm("sd_ft_io")] + sd_stars())(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(arw([])),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  ).then_(call_fl).then_(
    scalar_piece(
      "ft_fl_post",
      after_dd_body,
      call_fl.exit_(),
      [],
      a[7],
      rws=ft_rws,
      vcs=[
        // VC 1: fast_loop returned 0
        seq([
          ft_subst_clean,
          ft_len_roots,
          sd_witness([ll1, dd1]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              arw([]),
              @tactics.thenl(
                @tactics.conj_tac,
                @list.List([
                  arw([]),
                  seq([
                    @tactics.disj1_tac,
                    ft_close_h(word("c0"), word("c4"), word("c40"), word("c48"), word("c52"), word("c56"), word("c60"), "(ring : \{bs})", "(buf : \{bs})"),
                  ]),
                ]),
              ),
            ]),
          ),
        ]),
        // VC 2: fast_loop returned 1
        seq([
          ft_subst_clean,
          ft_len_roots,
          sd_witness([ll1, dd1]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              arw([]),
              @tactics.thenl(
                @tactics.conj_tac,
                @list.List([
                  arw([]),
                  seq([
                    @tactics.disj2_tac,
                    sd_witness([
                      "(k : Num)", word("u1"), word("o1"), word("h1"), word("n1"), word("hi1"), word("p1"),
                      "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})",
                    ]),
                    @tactics.repeat_tac(@tactics.conj_tac),
                    (g) => {
                      if @logic.head_name(g.1) == "star" {
                        ft_close_h(word("u1"), word("o1"), "word_add(\{word("c40")},word_sub(\{word("o1")},\{word("c4")}))", word("h1"), word("n1"), word("hi1"), word("p1"), "(r1 : \{bs})", "(b1 : \{bs})")(g)
                      } else {
                        @tactics.first(
                          @list.List([
                            @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
                            @logic.solve(arw([])),
                          ]),
                        )(g)
                      }
                    },
                  ]),
                ]),
              ),
            ]),
          ),
        ]),
      ],
    ),
  )
  let p_fl_h = p_fl_raw.hide_vars(["droot1 : " + bs])
  let ft_bridge_vc = seq([
    ft_subst_clean,
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]))),
    @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
    sd_witness(["(root1 : \{bs})"]),
    arw([]),
  ])
  let p_dd_bridge = scalar_piece(
    "ft_dd_bridge",
    after_ll_body,
    call_dd.exit_(),
    [],
    p_fl_h.entry(),
    rws=ft_rws,
    vcs=[ft_bridge_vc],
  )
  let p_dd = p_dd_raw.then_(p_dd_bridge).then_(p_fl_h).hide_vars(["llroot1 : " + bs])
  let p_ll_bridge = scalar_piece(
    "ft_ll_bridge",
    body,
    call_ll.exit_(),
    [],
    p_dd.entry(),
    rws=ft_rws,
    vcs=[ft_bridge_vc],
  )
  ctx.finish(f, p_headroom.then_(p_ll).then_(p_ll_bridge).then_(p_dd))
}

///|
/// Verified `phase == TOKENS && sub != 1` dispatch pass of `raw_body`:
/// calls `fast_tokens` (func 25); on return 1 jumps directly to the outer
/// loop backedge at strictly smaller rank; on return 0 falls back to
/// `token` (func 20), branching on `next == 0` (starved exit) vs `next != 0`
/// (loop backedge).
fn sd_token_fast_pass(
  ctx : Calls,
  fast_tokens : Contract,
  token : Contract,
) -> Unit raise {
  let name = "parse_token"
  let vars = ["c4 : Word[32]", "c40 : Word[32]", "c60 : Word[32]"] +
    token.vars[4:token.vars.length() - 1].to_owned() +
    [
      "base : " + bs,
      "buf : " + bs,
      "llroot : " + bs,
      "droot : " + bs,
      "ring : " + bs,
      "ll : " + sd_ns,
      "dd : " + sd_ns,
      "q0 : Num",
    ]
  let body = sd_pass_context(vars)
  let bind_tok = (s : String) => {
    let sub = @list.List([
      (tm(word("i")), tm(word("off"))),
      (tm(word("n")), tm(word("len"))),
    ])
    @term_syntax.print_term(@kernel.vsubst(sub, tm(s)))
  }
  let tok_clean = "(\{word("sub")} == word(0) && \{word("got0")} == word(0) && \{word("depth0")} == word(0))"
  let ft_guard_tok = "sd_ft_tok_guard(\{word("p")},\{word("src")},\{word("i")},\{word("n")},\{word("dst")},\{word("off")},\{word("cap")}," +
    "\{word("used0")},\{word("c4")},\{word("win0")},\{word("hold0")},\{word("bits0")},\{word("hist0")},\{word("c60")}," +
    "\{word("got0")},\{word("depth0")},\{word("sub")}," +
    "(base : \{bs}),(input : \{bs}),(buf : \{bs}),(llroot : \{bs}),(droot : \{bs}),\{sd_lrows},\{sd_drows},(ring : \{bs})," +
    "(ll : \{sd_ns}),(dd : \{sd_ns}),(q0 : Num))"
  let fact = "(\{ft_guard_tok}) && (\{bind_tok(sd_tok_guard)})"
  let regs = sd_dispatch_regs()
  let fields = Map([
    (0, word("used0")),
    (4, word("c4")),
    (60, word("c60")),
    (108, word("sub")),
  ])
  let rest_store = "sd_ft_tok_rest(\{word("p")},\{word("src")},\{word("i")},\{word("dst")},\{word("off")}," +
    "\{word("c40")},\{word("win0")},\{word("hold0")},\{word("bits0")},\{word("hist0")}," +
    "\{word("got0")},\{word("depth0")},\{word("acc0")},\{word("code0")},\{word("last")}," +
    "\{word("count0")},\{word("dist0")},\{word("base0")},\{word("extra0")}," +
    "(input : \{bs}),(llroot : \{bs}),(droot : \{bs}),\{sd_lrows},\{sd_drows},(ring : \{bs}),(buf : \{bs}))"
  let path : OutputPath = {
    name,
    body,
    regs,
    fields,
    stores: [rest_store],
    guard_: fact,
    serial: 0,
  }
  let code = sd_pass_code()
  let other = sd_arms(code[23], 2)
  let parser = sd_arms(other[4], 2)
  let op = parser[3]
  let arm = sd_arms(op, 1)
  let pending = "wasm_bool(\{word("sub")} == word(1))"
  let tests = [10, 11, 4, 9].map(k => sd_on(sd_is_phase(k), false)) +
    [sd_on(sd_is_phase(8), true), sd_on(pending, false)]
  let guard_ = tm(tests.join(" && "))
  let start = path.prefix(ctx, guard_)
  let choice = path.pending(ctx, false, true, guard_)
  // After start & choice: regs has [10]=used0, [9]=c4, [12]=c60.
  let ll1 = "(llroot1 : \{bs})"
  let dd1 = "(droot1 : \{bs})"
  let tok_extra = "sd_tok_extra(\{word("p")},\{word("acc0")},\{word("code0")},\{word("last")},\{word("count0")},\{word("dist0")},\{word("base0")},\{word("extra0")})"
  let ft_frame_core = "((gs : List[Value]) => (ms : Num) => star(\{tok_extra},(fp : \{rty})(gs,ms)))"
  let ft_frame = "((gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{fact}) && star(\{tok_extra},(fp : \{rty})(gs,ms),h))"
  let tok_keep = (llr : String, ddr : String) =>
    "sd_tok_keep_fast(\{word("p")},\{word("dst")},\{word("off")},\{word("c4")},\{word("c40")},\{word("c60")},\{llr},\{ddr},(ring : \{bs}),(buf : \{bs}))"
  let tok_fp = (llr : String, ddr : String) =>
    "((gs : List[Value]) => (ms : Num) => star(\{tok_keep(llr, ddr)},(fp : \{rty})(gs,ms)))"
  let tok_res = (llr : String, ddr : String) =>
    "sd_token_result(\{word("p")},\{word("src")},\{word("i")},\{word("n")},\{sd_tok_initial.join(",")},(input : \{bs}),\{sd_lrows},\{sd_drows},\{tok_fp(llr, ddr)})"
  let fast_mem_core = (
    c0v : String, c4v : String, c40v : String, h1v : String, n1v : String, hi1v : String, p1v : String,
    rv : String, bv : String, llr : String, ddr : String,
  ) =>
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "star(pts(val(word_add(\{word("p")},word(0))),serialise_i32(\{c0v}))," +
    "star(pts(val(word_add(p,word(4))),serialise_i32(\{c4v}))," +
    "star(pts(val(word_add(p,word(68))),serialise_i32(\{word("got0")}))," +
    "star(pts(val(word_add(p,word(76))),serialise_i32(\{word("depth0")}))," +
    "star(pts(val(word_add(p,word(108))),serialise_i32(\{word("sub")}))," +
    "star(sd_ft_rest(p,\{word("src")},\{word("i")},\{word("dst")},\{word("off")},\{c40v},\{word("win0")},\{h1v},\{n1v},\{hi1v},\{p1v},(input : \{bs}),\{llr},\{ddr},\{sd_lrows},\{sd_drows},\{rv},\{bv}),\{ft_frame_core}(gs,ms)))))))(h)"
  let fast_one_body = "(\{tok_clean} && " +
    "(∃ k : Num, ∃ u1 : Word[32], ∃ o1 : Word[32], ∃ h1 : Word[32], ∃ n1 : Word[32], ∃ hi1 : Word[32], ∃ p1 : Word[32], ∃ q1 : Num, ∃ r1 : \{bs}, ∃ b1 : \{bs}, " +
    "0 < k && val(used0) <= val(u1) && val(u1) <= val(n) && val(c4) < val(o1) && val(o1) <= val(cap) && " +
    "val(n1) < 8 && val(hi1) <= 32768 && val(p1) < 32768 && (q0 : Num) < q1 && " +
    "q1+val(n1) == 8*(LENGTH((base : \{bs}))+val(u1)) && val(h1) == le_bits(APPEND(base,input),q1,val(n1)) && " +
    "sd_fast_trace(k,(ll : \{sd_ns}),(dd : \{sd_ns}),APPEND(base,input),val(win0),q0,val(hist0),val(c60),val(c4),(ring : \{bs}),(buf : \{bs}),q1,val(hi1),val(p1),val(o1),r1,b1) && " +
    "(\{fast_mem_core("u1", "o1", "word_add(c40,word_sub(o1,c4))", "h1", "n1", "hi1", "p1", "r1", "b1", ll1, dd1)})(gs,ms,h)))"
  def(
    "sd_ft_one",
    "sd_ft_one(\{word("p")},\{word("src")},\{word("i")},\{word("n")},\{word("dst")},\{word("off")},\{word("cap")}," +
    "\{word("used0")},\{word("c4")},\{word("c40")},\{word("win0")},\{word("hist0")},\{word("c60")}," +
    "\{word("got0")},\{word("depth0")},\{word("sub")}," +
    "\{word("acc0")},\{word("code0")},\{word("last")},\{word("count0")},\{word("dist0")},\{word("base0")},\{word("extra0")}," +
    "(base : \{bs}),(input : \{bs}),(buf : \{bs}),\{ll1},\{dd1},\{sd_lrows},\{sd_drows},(ring : \{bs})," +
    "(ll : \{sd_ns}),(dd : \{sd_ns}),(q0 : Num),(fp : \{rty}),(gs : List[Value]),(ms : Num),(h : \{heap})) == (\{fast_one_body})",
  )
  let fast_one_gprop = (llr : String, ddr : String) =>
    "sd_ft_one(\{word("p")},\{word("src")},\{word("i")},\{word("n")},\{word("dst")},\{word("off")},\{word("cap")}," +
    "\{word("used0")},\{word("c4")},\{word("c40")},\{word("win0")},\{word("hist0")},\{word("c60")}," +
    "\{word("got0")},\{word("depth0")},\{word("sub")}," +
    "\{word("acc0")},\{word("code0")},\{word("last")},\{word("count0")},\{word("dist0")},\{word("base0")},\{word("extra0")}," +
    "(base : \{bs}),(input : \{bs}),(buf : \{bs}),\{llr},\{ddr},\{sd_lrows},\{sd_drows},(ring : \{bs})," +
    "(ll : \{sd_ns}),(dd : \{sd_ns}),(q0 : Num),(fp : \{rty}))"
  let fast_one_pred = (llr : String, ddr : String) =>
    "\{fast_one_gprop(llr, ddr)}(gs,ms,h)"
  let regs_starved = regs.copy()
  regs_starved[22] = word("word(0)")
  let regs_fast = regs.copy()
  regs_fast[22] = word("word(8)")
  regs_fast[8] = word("word(8)")
  let regs_slow = regs.copy()
  regs_slow[22] = "FST(\{tok_res(ll1, dd1)})"
  regs_slow[8] = "FST(\{tok_res(ll1, dd1)})"
  let post_target = tm(
    "\{state_lambda}∃ llroot1 : \{bs}, ∃ droot1 : \{bs}, LENGTH(llroot1) == 1024 && LENGTH(droot1) == 128 && " +
    "FST(\{tok_res(ll1, dd1)}) == word(0) && st(NIL,\{values(regs_starved)},SND(\{tok_res(ll1, dd1)}))(vs,lc,gs,ms,h)",
  )
  let jump_target = tm(
    "\{state_lambda}" +
    "(∃ llroot1 : \{bs}, ∃ droot1 : \{bs}, LENGTH(llroot1) == 1024 && LENGTH(droot1) == 128 && " +
    "st(NIL,\{values(regs_fast)},\{fast_one_gprop(ll1, dd1)})(vs,lc,gs,ms,h)) || " +
    "(∃ llroot1 : \{bs}, ∃ droot1 : \{bs}, LENGTH(llroot1) == 1024 && LENGTH(droot1) == 128 && " +
    "!(FST(\{tok_res(ll1, dd1)}) == word(0)) && st(NIL,\{values(regs_slow)},SND(\{tok_res(ll1, dd1)}))(vs,lc,gs,ms,h))",
  )
  // Build the label stacks matching parse_exit.mbt + backedge.mbt!
  let cons = (x : @kernel.Term, xs : @kernel.Term) => {
    @basics.list_mk_icomb("CONS", @list.List([x, xs]))
  }
  let dead = tm(@logic.sa_false)
  let outer_ls = cons(sd_exit_label(post_target), cons(jump_target, tm("(labs : List[\{@logic.sassn}])")))
  let middle_ls = cons(tm("(skip1 : \{@logic.sassn})"), outer_ls)
  let inner_ls = cons(tm("(skip2 : \{@logic.sassn})"), middle_ls)
  let inner_body = sd_jump_context(body, inner_ls, dead)
  let arm_body = arbitrary_labels(inner_body)
  let p_rws = sd_exp_rws() + [@words.thm("WORD_ADD_0"), @arith.thm("ADD_CLAUSES")]
  // Call 1: fast_tokens(p, src, i, n, dst, off, cap)
  let ft_call_args = [
    word("p"), word("src"), word("i"), word("n"), word("dst"), word("off"), word("cap"),
    word("used0"), word("c4"), word("c40"), word("win0"), word("hold0"), word("bits0"), word("hist0"), word("c60"),
    word("got0"), word("depth0"), word("sub"),
    "(base : \{bs})", "(input : \{bs})", "(buf : \{bs})", "(llroot : \{bs})", "(droot : \{bs})",
    sd_lrows, sd_drows, "(ring : \{bs})", "(ll : \{sd_ns})", "(dd : \{sd_ns})", "(q0 : Num)", ft_frame,
  ]
  let call_ft = ctx.call(arm_body, fast_tokens.name, ft_call_args, regs)
  let args_ft = scalar_piece(
    "pt_ft_args",
    arm_body,
    start.exit_(),
    arm[:7].to_owned(),
    call_ft.entry(),
    rws=p_rws,
    vcs=[
      seq([
        @tactics.first_assum(u => {
          guard @logic.head_name(@kernel.concl(u)) == "sd_ft_tok_guard" else { return @tactics.no_tac }
          @tactics.strip_assume_tac(@simp.pure_once_rewrite_rule(ths([thm("sd_ft_tok_guard")]))(u))
        }),
        @tactics.repeat_tac(@tactics.conj_tac),
        (g) => {
          if @logic.head_name(g.1) == "star" {
            seq([
              sd_fact(
                "sd_ft_tok_to_fast",
                [
                  word("p"), word("src"), word("i"), word("dst"), word("off"),
                  word("used0"), word("c4"), word("c40"), word("win0"), word("hold0"), word("bits0"), word("hist0"), word("c60"),
                  word("got0"), word("depth0"), word("sub"),
                  word("acc0"), word("code0"), word("last"), word("count0"), word("dist0"), word("base0"), word("extra0"),
                  "(input : \{bs})", "(llroot : \{bs})", "(droot : \{bs})", sd_lrows, sd_drows, "(ring : \{bs})", "(buf : \{bs})",
                  "(fp : \{rty})", "(gs : List[Value])", "(ms : Num)",
                ],
                @tactics.first_assum(t => @tactics.accept_tac(t)),
              ),
              @tactics.first_assum(eq_t => {
                guard @basics.is_eq(@kernel.concl(eq_t)) && @logic.show(@kernel.concl(eq_t)).contains("sd_ft_tok_rest") else { return @tactics.no_tac }
                let eq2 = @simp.rewrite_rule(ths([@words.thm("WORD_ADD_0")] + sd_stars()))(eq_t)
                @tactics.first_assum(h_star => {
                  guard @logic.head_name(@kernel.concl(h_star)) == "star" else { return @tactics.no_tac }
                  let h2 = @simp.rewrite_rule(ths([eq2] + sd_stars()))(h_star)
                  seq([rw(sd_stars()), @tactics.accept_tac(h2)])
                })
              }),
            ])(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(
                  seq([
                    @tactics.first_assum(t => {
                      guard @basics.is_eq(@kernel.concl(t)) && @basics.aconv(@equal.lhs(@kernel.concl(t)), tm("val(\{word("n")})")) else { return @tactics.no_tac }
                      @simp.pure_rewrite_tac(ths([@equal.sym(t)]))
                    }),
                    @tactics.first_assum(t => @tactics.accept_tac(t)),
                  ]),
                ),
                @logic.solve(rw([])),
              ]),
            )(g)
          }
        },
      ]),
    ],
  ).then_(call_ft)
  // Step 2: arm[8] (If on rc: then -> word(8), else -> Call(20) token)
  let arm8_vars = ["rc : Word[32]", "llroot1 : " + bs, "droot1 : " + bs]
  let arm8_body = @bool.list_mk_forall(
    @list.List(@basics.strip_forall(arm_body).0.to_array() + arm8_vars.map(v => tm("(\{v})"))),
    @basics.strip_forall(arm_body).1,
  )
  let arm8_in_mem = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "(\{fact}) && LENGTH(\{ll1}) == 1024 && LENGTH(\{dd1}) == 128 && " +
    "((\{word("rc")} == word(0) && (\{fast_mem_core("used0", "c4", "c40", "hold0", "bits0", "hist0", "c60", "(ring : \{bs})", "(buf : \{bs})", ll1, dd1)})(gs,ms,h)) || " +
    "(\{word("rc")} == word(1) && \{fast_one_pred(ll1, dd1)}))"
  let out_rc = "(if \{word("rc")} == word(0) { FST(\{tok_res(ll1, dd1)}) } else { word(8) })"
  let out_mem = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "LENGTH(\{ll1}) == 1024 && LENGTH(\{dd1}) == 128 && " +
    "(if \{word("rc")} == word(0) { SND(\{tok_res(ll1, dd1)})(gs,ms,h) } else { \{fast_one_pred(ll1, dd1)} })"
  let arm8_post = tm("st(\{values([out_rc])},\{values(regs)},\{out_mem})")
  let arm8_shared = tm("st(NIL,\{values(regs)},\{arm8_in_mem})")
  let arm8_then = scalar_piece(
    "pt_arm8_then",
    arm8_body,
    tm("st(NIL,\{values(regs)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => !(\{word("rc")} == word(0)) && (\{arm8_in_mem})(gs,ms,h))"),
    sd_arms(arm[8], 1),
    arm8_post,
    rws=p_rws,
    vcs=[seq([@tactics.undisch_tac(tm("!(\{word("rc")} == word(0))")), arw([])])],
  )
  let tok_call_args = [
    word("p"), word("src"), word("i"), word("n"),
  ] + sd_tok_initial + ["(input : \{bs})", sd_lrows, sd_drows, tok_fp(ll1, dd1)]
  let call_tok = ctx.call(arm8_body, token.name, tok_call_args, regs)
  let arm8_else_ops = sd_arms(arm[8], 2)
  let len_roots = tm("LENGTH(\{ll1}) == 1024 && LENGTH(\{dd1}) == 128")
  let arm8_else_raw = scalar_piece(
    "pt_arm8_else_args",
    arm8_body,
    tm("st(NIL,\{values(regs)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => \{word("rc")} == word(0) && (\{arm8_in_mem})(gs,ms,h))"),
    arm8_else_ops[:arm8_else_ops.length() - 1].to_owned(),
    call_tok.entry(),
    rws=p_rws,
    vcs=[
      // VC 1: rc == word(0) && fast_mem_core
      seq([
        @tactics.first_assum(u => {
          guard @logic.head_name(@kernel.concl(u)) == "sd_ft_tok_guard" else { return @tactics.no_tac }
          @tactics.strip_assume_tac(@simp.pure_once_rewrite_rule(ths([thm("sd_ft_tok_guard")]))(u))
        }),
        @tactics.repeat_tac(@tactics.conj_tac),
        (g) => {
          if @logic.head_name(g.1) == "star" {
            seq([
              sd_fact(
                "sd_ft_tok_to_slow",
                [
                  word("p"), word("src"), word("i"), word("dst"), word("off"),
                  word("used0"), word("c4"), word("c40"), word("win0"), word("hold0"), word("bits0"), word("hist0"), word("c60"),
                  word("got0"), word("depth0"), word("sub"),
                  word("acc0"), word("code0"), word("last"), word("count0"), word("dist0"), word("base0"), word("extra0"),
                  "(input : \{bs})", ll1, dd1, sd_lrows, sd_drows, "(ring : \{bs})", "(buf : \{bs})",
                  "(fp : \{rty})", "(gs : List[Value])", "(ms : Num)",
                ],
                @tactics.first_assum(t => @tactics.accept_tac(t)),
              ),
              @tactics.first_assum(eq_t => {
                guard @basics.is_eq(@kernel.concl(eq_t)) && @logic.show(@kernel.concl(eq_t)).contains("sd_tok_keep_fast") else { return @tactics.no_tac }
                let eq2 = @simp.rewrite_rule(ths([@words.thm("WORD_ADD_0"), @arith.thm("ADD_CLAUSES")] + sd_stars()))(eq_t)
                @tactics.first_assum(h_star => {
                  guard @logic.head_name(@kernel.concl(h_star)) == "star" else { return @tactics.no_tac }
                  let h2 = @simp.rewrite_rule(ths([eq2] + sd_stars()))(h_star)
                  seq([rw(sd_stars()), @tactics.accept_tac(h2)])
                })
              }),
            ])(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
                @logic.solve(rw([])),
              ]),
            )(g)
          }
        },
      ]),
      // VC 2: rc == word(1) && rc == word(0) -> contradiction
      seq([
        @tactics.undisch_tac(tm("\{word("rc")} == word(0)")),
        @tactics.undisch_tac(tm("\{word("rc")} == word(1)")),
        rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0"), @words.thm("VAL_WORD_1")]),
        @int.asm_arith_tac,
      ]),
    ],
  ).then_(call_tok)
  let arm8_else = arm8_else_raw.post_under(
    arm8_post,
    tm("\{word("rc")} == word(0)"),
    seq([
      rw([thm("st"), @lists.thm("APPEND")]),
      @tactics.conv_tac(sd_beta()),
      strip,
      arw([@lists.thm("APPEND")]),
    ]),
    len_roots,
  )
  let arm8_br_under = sd_fr_branch(arm[8], "rc", arm8_then, arm8_else, arm8_shared)
  // Discharge the pure hypothesis `len_roots` into the precondition of arm8_br_under!
  let arm8_br = {
    let ba = parts(@kernel.concl(arm8_br_under.safe))
    let dis = @bool.disch(len_roots, arm8_br_under.safe)
    let safe_pure = @bool.mp(
      @bool.ispecl(
        @list.List(ba[:5].to_owned() + [len_roots, ba[5], ba[6], ba[7], ba[8]]),
        thm("sl_pure_g"),
      ),
      dis,
    )
    let pre_tac = seq([
      rw([thm("sd_entails")]),
      @tactics.conv_tac(sd_beta()),
      gen,
      @tactics.disch_then(h => {
        let h_beta = @equal.conv_rule(sd_beta(), @simp.pure_once_rewrite_rule(ths([thm("st")]))(h))
        let fs = sd_flat(h_beta)
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            seq([
              @tactics.conj_tac,
              @tactics.first(@list.List(fs.map(u => @tactics.accept_tac(u)))),
            ]),
            @tactics.accept_tac(h),
          ]),
        )
      }),
    ])
    let pre_ent = @tactics.prove(
      @basics.list_mk_icomb("sd_entails", @list.List([ba[5], parts(@kernel.concl(safe_pure))[5]])),
      pre_tac,
    )
    let pre_ok = @simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(pre_ent)
    let pa = parts(@kernel.concl(safe_pure))
    let safe = @bool.mp(
      @bool.ispecl(@list.List(pa[:6].to_owned() + [ba[5]] + pa[6:9].to_owned()), thm("sl_pre_g")),
      @bool.conj(pre_ok, safe_pure),
    )
    let dis_t = @bool.disch(len_roots, arm8_br_under.term)
    let ta = parts(@kernel.concl(arm8_br_under.term))
    let term_pure = @bool.mp(
      @bool.ispecl(@list.List(ta[:3].to_owned() + [len_roots, ta[3], ta[4], ta[5]]), thm("sd_term_pure")),
      dis_t,
    )
    let ent_t = @tactics.prove(
      @basics.list_mk_icomb("sd_entails", @list.List([ta[3], parts(@kernel.concl(term_pure))[3]])),
      pre_tac,
    )
    let term = @bool.mp(
      @bool.ispecl(
        @list.List(ta[:3].to_owned() + [parts(@kernel.concl(term_pure))[3], ta[3], ta[4], ta[5]]),
        thm("sl_term_pre"),
      ),
      @bool.conj(@simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(ent_t), term_pure),
    )
    { safe, term }
  }
  // Hide (rc, llroot1, droot1) around arm8_br's post -> wait: keep them hidden on arm8_post_ex so parser[4:] can pick them up!
  let arm8_post_ex = {
    let qs = arm8_vars.map(v => "∃ \{v}, ").join("")
    tm("\{state_lambda}\{qs}st(\{values([out_rc])},\{values(regs)},\{out_mem})(vs,lc,gs,ms,h)")
  }
  let arm8_to_ex = scalar_piece(
    "pt_arm8_to_ex",
    arm8_body,
    arm8_post,
    [],
    arm8_post_ex,
    rws=p_rws,
    vcs=[seq([sd_witness([word("rc"), ll1, dd1]), arw([])])],
  )
  let arm8_h = arm8_br.then_(arm8_to_ex).hide_vars(arm8_vars)
  // Bridge call_ft.exit_() -> arm8_h.entry() (2 VCs: zero and one!)
  let ft_to_arm8 = scalar_piece(
    "pt_ft_to_arm8",
    arm_body,
    call_ft.exit_(),
    [],
    arm8_h.entry(),
    rws=p_rws,
    vcs=[
      // VC 1: fast_tokens returned 0
      seq([
        sd_witness([ll1, dd1]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
            @logic.solve(seq([@tactics.disj1_tac, @tactics.repeat_tac(@tactics.conj_tac), @tactics.first(@list.List([@logic.solve(rw([])), @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))])), ])),
          ]),
        ),
      ]),
      // VC 2: fast_tokens returned 1
      seq([
        sd_witness([ll1, dd1]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
            @logic.solve(
              seq([
                @tactics.disj2_tac,
                rw([thm("sd_ft_one")]),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.first(
                  @list.List([
                    @logic.solve(rw([])),
                    @logic.solve(
                      seq([
                        sd_witness([
                          "(k : Num)", word("u1"), word("o1"), word("h1"), word("n1"), word("hi1"), word("p1"),
                          "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})",
                        ]),
                        @tactics.conv_tac(sd_beta()),
                        @tactics.repeat_tac(@tactics.conj_tac),
                        @tactics.first(
                          @list.List([
                            @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
                            @logic.solve(
                              seq([
                                rw([@words.thm("WORD_ADD_0")] + sd_stars()),
                                @tactics.first_assum(u => {
                                  guard @logic.head_name(@kernel.concl(u)) == "star" else { return @tactics.no_tac }
                                  @tactics.accept_tac(@simp.rewrite_rule(ths([@words.thm("WORD_ADD_0")] + sd_stars()))(u))
                                }),
                              ]),
                            ),
                          ]),
                        ),
                      ]),
                    ),
                  ]),
                ),
              ]),
            ),
          ]),
        ),
      ]),
    ],
  )
  let arm_full = args_ft.then_(ft_to_arm8).then_(arm8_h)
  // Wrap arm_full in parser[3] (phase == 8 -> true), then specialize labels to inner_ls!
  let choose_on_inner = sd_pass_arm(
    arm_body,
    parser[3],
    sd_is_phase(8),
    true,
    arm_full,
    guard_,
  ).on_labels(inner_ls)
  let cmp_ph8 = scalar_piece(
    "pt_cmp_ph8",
    inner_body,
    start.exit_(),
    parser[:3].to_owned(),
    choose_on_inner.entry(),
    rws=p_rws,
  )
  let choose = cmp_ph8.then_(choose_on_inner)
  // Step 3: parser[4..9] (`Local_tee 22; Eqz; Br_if 2; Local_get 22; Local_set 8`) for fixed (rc, llroot1, droot1), then hide!
  let regs_tee = regs.copy()
  regs_tee[22] = out_rc
  let tee_state = tm("st(NIL,\{values(regs_tee)},\{out_mem})")
  let eqz_val = "wasm_bool(\{out_rc} == word(0))"
  let inner_arm8_body = @bool.list_mk_forall(
    @list.List(@basics.strip_forall(inner_body).0.to_array() + arm8_vars.map(v => tm("(\{v})"))),
    @basics.strip_forall(inner_body).1,
  )
  let tee_piece = scalar_piece(
    "pt_tee_eqz",
    inner_arm8_body,
    arm8_post,
    parser[4:6].to_owned(),
    tm("st(\{values([eqz_val])},\{values(regs_tee)},\{out_mem})"),
    rws=p_rws,
  )
  // Br_if 2 -> if eqz_val != 0 (out_rc == 0) jump to label 2 (sd_exit_label(post_target)),
  // else (out_rc != 0) fall through to reload (Local_get 22; Local_set 8) -> jump_target!
  let ia = parts(@basics.strip_forall(inner_arm8_body).1)
  let br_not_taken = tm(
    "st(NIL,\{values(regs_tee)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => !(\{out_rc} == word(0)) && (\{out_mem})(gs,ms,h))",
  )
  let br2_rule = normal(
    @bool.ispecl(
      @list.List(
        ia[:5].to_owned() +
        parts(tee_state) +
        [tm(word(eqz_val)), tm("2"), tm("(NIL : List[B_e])"), br_not_taken, inner_ls],
      ),
      thm("sl_br_if_st_g"),
    ),
  )
  let (br2_take, br2_skip) = @basics.dest_conj(@basics.dest_imp(@kernel.concl(br2_rule)).0)
  let br2_taken = @tactics.prove(
    br2_take,
    seq([
      @tactics.disch_tac,
      @tactics.match_mp_tac(thm("sl_br_st_g")),
      rw([
        @lists.thm("LENGTH"),
        @lists.thm("EL"),
        @lists.thm("TL"),
        @lists.thm("HD"),
        arith("2 == SUC(SUC(0))"),
        arith("∀ n : Num, SUC(SUC(0)) < SUC(SUC(SUC(n)))"),
      ]),
      gen,
      @tactics.disch_tac,
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("st")]))),
      @tactics.rule_assum_tac(t => @equal.conv_rule(sd_beta(), t)),
      @logic.split_conjs(),
      sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
      @logic.beta_goal(),
      @logic.have(
        "\{out_rc} == word(0)",
        seq([
          @tactics.first_x_assum(u => {
            guard @logic.show(@kernel.concl(u)).contains("wasm_bool") else { return @tactics.no_tac }
            @tactics.mp_tac(u)
          }),
          rw([thm("wasm_bool_zero")]),
        ]),
      ),
      @logic.have(
        "\{word("rc")} == word(0)",
        seq([
          @tactics.undisch_tac(tm("\{out_rc} == word(0)")),
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(seq([rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac]))),
          @tactics.disch_tac,
          arw([]),
        ]),
      ),
      @logic.have(
        "FST(\{tok_res(ll1, dd1)}) == word(0)",
        seq([
          @tactics.undisch_tac(tm("\{out_rc} == word(0)")),
          arw([]),
        ]),
      ),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([]))),
      arw([@lists.thm("APPEND"), thm("st"), thm("tbv_results"), @lists.thm("LENGTH")]),
      sd_witness([ll1, dd1]),
      arw([]),
      @tactics.first_x_assum(u => {
        guard @logic.show(@kernel.concl(u)).contains("SND(sd_token_result") else { return @tactics.no_tac }
        @tactics.mp_tac(u)
      }),
      arw([]),
    ]),
  )
  let br2_skipped = @tactics.prove(
    br2_skip,
    seq([
      @tactics.disch_then(wb => {
        let ne = @simp.pure_rewrite_rule(ths([thm("wasm_bool_zero")]))(wb)
        seq([
          @tactics.match_mp_tac(thm("sl_nil_st_g")),
          gen,
          @tactics.disch_then(h => {
            let fs = sd_flat(@equal.conv_rule(sd_beta(), h))
            seq([
              rw([thm("st")]),
              @tactics.conv_tac(sd_beta()),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List(
                  [@logic.solve(@tactics.accept_tac(ne)), @logic.solve(rw([]))] +
                  fs.map(u => @logic.solve(@tactics.accept_tac(u))),
                ),
              ),
            ])
          }),
        ])
      }),
    ]),
  )
  let br2_safe = normal(
    @simp.rewrite_rule(ths([@lists.thm("APPEND")]))(
      @bool.mp(br2_rule, @bool.conj(br2_taken, br2_skipped)),
    ),
  )
  let br2_piece = Piece::{ safe: br2_safe, term: @logic.term_of_bound(module_ok(), br2_safe) }
  let reload_piece = scalar_piece(
    "pt_reload",
    inner_arm8_body,
    br_not_taken,
    parser[7:].to_owned(),
    jump_target,
    rws=p_rws,
    vcs=[
      @tactics.thenl(
        @class.asm_cases_tac(tm("\{word("rc")} == word(0)")),
        @list.List([
          @tactics.pop_assum(rc0 => {
            seq([
              @tactics.rule_assum_tac(@simp.rewrite_rule(ths([rc0]))),
              @tactics.disj2_tac,
              sd_witness([ll1, dd1]),
              arw([rc0]),
            ])
          }),
          @tactics.pop_assum(rcn => {
            seq([
              @tactics.rule_assum_tac(@simp.rewrite_rule(ths([rcn]))),
              @tactics.disj1_tac,
              sd_witness([ll1, dd1]),
              arw([rcn]),
            ])
          }),
        ]),
      ),
    ],
  )
  let tail_after_choose = tee_piece.then_(br2_piece).then_(reload_piece).hide_vars(arm8_vars)
  // Now wrap parser (`choose.then_(tail_after_choose)`) inside `other[4]` (`pending == 0`),
  // `code[23]` (`phase != 4`), `code[24]` (`Br 1` -> `jump_target`), and outer `Block`!
  let parsed = choose.then_(tail_after_choose)
  let which = sd_pass_arm(
    inner_body,
    other[4],
    pending,
    false,
    parsed,
    guard_,
  )
  let selected = choice.on_labels(middle_ls).then_(which)
  let top = sd_pass_arm(
    sd_jump_context(body, middle_ls, jump_target),
    code[23],
    sd_is_phase(4),
    false,
    selected,
    guard_,
  )
  let cmp_ph4 = scalar_piece(
    "pt_cmp_ph4",
    sd_jump_context(body, outer_ls, jump_target),
    start.exit_(),
    code[20:23].to_owned(),
    top.entry(),
    rws=p_rws,
  )
  // Br 1 at code[24]: jumps from jump_target to label 1 of outer_ls (= jump_target)!
  let oa = parts(@basics.strip_forall(sd_jump_context(body, outer_ls, dead)).1)
  let br1_raw = @bool.mp(
    @bool.ispecl(
      @list.List(oa[:5].to_owned() + [tm("1"), outer_ls]),
      thm("sl_br_g"),
    ),
    @tactics.prove(
      @basics.list_mk_icomb(
        "<",
        @list.List([tm("1"), @basics.mk_icomb(tm("LENGTH"), outer_ls)]),
      ),
      rw([
        @lists.thm("LENGTH"),
        arith("1 == SUC(0)"),
        arith("∀ n : Num, SUC(0) < SUC(SUC(n))"),
      ]),
    ),
  )
  let b1a = parts(@kernel.concl(br1_raw))
  let br1_pre_thm = @tactics.prove(
    @basics.list_mk_icomb("sd_entails", @list.List([jump_target, b1a[5]])),
    seq([
      rw([thm("sd_entails")]),
      @tactics.conv_tac(sd_beta()),
      gen,
      @tactics.disch_then(h => {
        seq([
          sd_witness(["(NIL : List[Value])", "(vs : List[Value])"]),
          rw([
            @lists.thm("APPEND"),
            @lists.thm("EL"),
            @lists.thm("TL"),
            @lists.thm("HD"),
            arith("1 == SUC(0)"),
          ]),
          @tactics.accept_tac(h),
        ])
      }),
    ]),
  )
  let br1_safe = @bool.mp(
    @bool.ispecl(
      @list.List(b1a[:6].to_owned() + [jump_target] + b1a[6:9].to_owned()),
      thm("sl_pre_g"),
    ),
    @bool.conj(
      @simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(br1_pre_thm),
      br1_raw,
    ),
  )
  let br1_piece = Piece::{ safe: br1_safe, term: @logic.term_of_bound(module_ok(), br1_safe) }
  let loop_ = ops(sd_raw_proto())[16]
  let block = sd_arms(loop_, 1)[0]
  let body_run = start
    .on_labels(outer_ls)
    .then_(cmp_ph4)
    .then_(top)
    .then_(br1_piece)
  // Wrap in Block(None, code): pops sd_exit_label(post_target) from outer_ls -> post = post_target, labels = CONS(jump_target, labs)!
  let ba = parts(@kernel.concl(body_run.safe))
  let b_ty = @kernel.rand(parts(block)[0])
  let b_stack = parts(ba[5])
  let b_outer = parts(ba[8])[1]
  let blk_rule = @bool.ispecl(
    @list.List(ba[:5].to_owned() + b_stack + [b_ty, ba[6], post_target, b_outer]),
    thm("sl_block_st_g"),
  )
  let app = @simp.pure_rewrite_rule(ths([@lists.thm("APPEND"), @class.thm("ETA_AX")]))
  let blk_norm = app(normal(blk_rule))
  let blk_need = @basics.dest_imp(@kernel.concl(blk_norm)).0
  let blk_lab = parts(@kernel.rand(blk_need))[0]
  let blk_conseq = @bool.ispecl(
    @list.List(ba[:6].to_owned() + [ba[5], ba[6], ba[7], post_target, ba[8], cons(blk_lab, b_outer)]),
    thm("sl_conseq_g"),
  )
  let bc = @basics.conjuncts(@basics.dest_imp(@kernel.concl(blk_conseq)).0).to_array()
  let b_pre_ok = @tactics.prove(bc[0], rw([]))
  let b_post_ok = @tactics.prove(bc[2], rw([]))
  let b_len_ok = @tactics.prove(bc[3], rw([@lists.thm("LENGTH")]))
  let b_lab_ok = @tactics.prove(
    bc[4],
    seq([
      @tactics.x_gen_tac(tm("(i : Num)")),
      @tactics.thenl(
        @tactics.struct_cases_tac(@bool.spec(tm("(i : Num)"), @nums.thm("num_CASES"))),
        @list.List([
          seq([
            rw([@lists.thm("EL"), @lists.thm("HD")]),
            @tactics.repeat_tac(@tactics.gen_tac),
            @tactics.conv_tac(sd_beta()),
            rw([@lists.thm("APPEND")]),
            @tactics.conv_tac(sd_beta()),
            @tactics.disch_then(u => @tactics.accept_tac(@bool.conjunct2(u))),
          ]),
          seq([
            rw([@lists.thm("EL"), @lists.thm("TL")]),
            @tactics.repeat_tac(@tactics.gen_tac),
            @tactics.disch_then(u => @tactics.accept_tac(@bool.conjunct2(u))),
          ]),
        ]),
      ),
    ]),
  )
  let blk_sup = app(
    normal(
      @bool.mp(
        blk_conseq,
        @bool.conj(b_pre_ok, @bool.conj(body_run.safe, @bool.conj(b_post_ok, @bool.conj(b_len_ok, b_lab_ok)))),
      ),
    ),
  )
  let pass_safe = @bool.mp(blk_norm, blk_sup)
  let pass_term = @logic.block_term(
    module_ok(),
    @logic.total_g(body_run.safe, body_run.term),
    b_stack[0],
    b_ty,
  )
  let pass = Piece::{ safe: pass_safe, term: pass_term }
  assert_true(@basics.aconv(parts(@kernel.concl(pass.safe))[6], parts(loop_)[1]), msg=name)
  let final_pass = pass.guarded(guard_).uniform()
  sd_fragment_total("sd_parse_token_pass_total", final_pass)
  sd_fragment_total("sd_parse_token_starved_total", final_pass)
}

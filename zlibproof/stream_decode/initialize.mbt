///|
let sd_zero = "REPLICATE(256,(word(0) : Word[8]))"

///|
let sd_head : String = "list_update(list_update(" +
  sd_zero +
  ",45,word(128)),12,word(1))"

///|
let sd_head_zlib : String = "list_update(list_update(list_update(list_update(" +
  sd_zero +
  ",24,word(1)),45,word(128)),12,word(12)),36,word(1))"

///|
let sd_head_gzip : String = "list_update(list_update(list_update(" +
  sd_zero +
  ",24,word(2)),45,word(128)),12,word(15))"

///|
let sd_args : Array[String] = ["p", "format"]

///|
let sd_len = "pts(val(word_sub((p : Word[32]),word(4))),serialise_i32((len : Word[32])))"

///|
let sd_check = "(!(val(len) < 40960) → LENGTH(header) == 256 && val(p)+256 <= 4294967296)"

///|
fn init_mem(xs : String) -> String {
  region(["pts(val((p : Word[32])),\{xs})", sd_len])
}

///|
fn init_body() -> Unit raise {
  let header = "(header : \{bs})"
  let p = "(p : Word[32])"
  let f = "(format : Word[32])"
  let len = "(len : Word[32])"
  def("sd_initial", "sd_initial == \{sd_head}")
  def("sd_initial_zlib", "sd_initial_zlib == \{sd_head_zlib}")
  def("sd_initial_gzip", "sd_initial_gzip == \{sd_head_gzip}")
  def(
    "sd_initial_for",
    "sd_initial_for(\{f}) == (if format == word(0) { sd_initial } " +
    "else if format == word(1) { sd_initial_zlib } else { sd_initial_gzip })",
  )
  def(
    "sd_init",
    "sd_init(\{len},\{f},\{header}) == (if val(len) < 40960 {((word(4294967288) : Word[32]),header)} " +
    "else if 2 < val(format) {(word(4294967295),header)} else {(word(0),sd_initial_for(format))})",
  )
  let arg = "sd_init(\{len},\{f},\{header})"
  let pre = init_mem(header)
  let post = init_mem("SND(\{arg})")
  let vars = "∀ p : Word[32], ∀ format : Word[32], ∀ len : Word[32], ∀ header : \{bs}, ∀ fp : \{rty}, "
  let cell = at("st_store_byte_offset", [
    "(v : List[Value])",
    "(lc : List[Value])",
    p,
    "(xs : \{bs})",
    "(fp : \{rty})",
    "(word(0) : Word[32])",
  ])
  @logic.record(
    "sd_header_byte",
    @bool.gen_all(
      @simp.rewrite_rule(
        ths([
          @words.thm("WORD_ADD_0"),
          @words.thm("VAL_WORD_0"),
          @arith.thm("ADD_CLAUSES"),
        ]),
      )(cell),
    ),
  )
  // Store a 32-bit word with val(x) <= 2 at offset 24 of REPLICATE(256, 0w)
  let a = "val(\{p})"
  let xs = "(xs : \{bs})"
  let off = "(off : Num)"
  let x = "(x : Word[32])"
  let mid = "take(4,drop(\{off},\{xs}))"
  let spliced = "APPEND(take(\{off},\{xs}),APPEND(serialise_i32(\{x}),drop(4,drop(\{off},\{xs}))))"
  let fr = region([
    "pts(\{a},take(\{off},\{xs}))",
    "pts(\{a}+\{off}+4,drop(4,drop(\{off},\{xs})))",
  ])
  let raw_store = normal(
    at("st_cell_store", [
      "(v : List[Value])",
      "(lc : List[Value])",
      "\{a}+\{off}",
      "deserialise_i32(\{mid})",
      fr,
      p,
      "(al : Num)",
      off,
      x,
    ]),
  )
  let _ = lemma(
    "sd_header_word",
    "∀ v : List[Value], ∀ lc : List[Value], ∀ p : Word[32], ∀ xs : \{bs}, ∀ al : Num, ∀ off : Num, ∀ fp : \{rty}, ∀ x : Word[32], " +
    "val(p)+LENGTH(xs) <= 4294967296 && off+4 <= LENGTH(xs) → " +
    "sl_triple(st(APPEND(v,\{values(["p","x"])}),lc,\{region(["pts(val((p : Word[32])),\{xs})"])})," +
    "[Store(T_i32,NONE,al,off)],st(v,lc,\{region(["pts(val((p : Word[32])),\{spliced})"])}))",
    seq([
      strip,
      @logic.have("\{off} <= LENGTH(\{xs})", @int.asm_arith_tac),
      @logic.have(
        "LENGTH(\{mid}) == 4",
        seq([@tactics.match_mp_tac(thm("bulk_slice_length")), arw([])]),
      ),
      @logic.have(
        "serialise_i32(deserialise_i32(\{mid})) == \{mid}",
        seq([
          @tactics.mp_tac(at("num_of_bytes_length_bound", [mid])),
          @tactics.mp_tac(at("le_bytes_num_of_bytes", [mid])),
          arw([
            @wasm.thm("serialise_i32"),
            @wasm.thm("deserialise_i32"),
            @words.thm("VAL_WORD"),
            @words.thm("DIMINDEX_32"),
          ]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          strip,
          @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
        ]),
      ),
      @tactics.mp_tac(raw_store),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@tactics.refl_tac, @tactics.all_tac]),
      ),
      @tactics.mp_tac(at("bulk_focus", [a, xs, off, "4"])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([arw([]), @tactics.disch_tac]),
      ),
      @simp.asm_simp_tac(
        ths([
          thm("bulk_splice"),
          thm("serialise_i32_length"),
          thm("star_assoc"),
          @class.thm("ETA_AX"),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_init_el_rep",
    "∀ n : Num, ∀ j : Num, ∀ b : Word[8], j < n → EL(j,REPLICATE(n,b)) == b",
    seq([
      @nums.induct_tac,
      @nums.induct_tac,
      rw([
        @lists.thm("REPLICATE"),
        @lists.thm("EL"),
        @lists.thm("TL"),
        @lists.thm("HD"),
        @arith.thm("LT_SUC"),
        arith("∀ i : Num, !(i < 0)"),
      ]),
      strip,
      @tactics.first_assum(ih => @tactics.match_mp_tac(ih)),
      arw([]),
    ]),
  )
  let zero_write = lemma(
    "sd_zero_store24",
    "∀ k : Num, k <= 2 → " +
    "APPEND(take(24,\{sd_zero}),APPEND(serialise_i32(word(k)),drop(4,drop(24,\{sd_zero})))) == " +
    "(if k == 0 { \{sd_zero} } else { list_update(\{sd_zero},24,word(k)) })",
    seq([
      strip,
      @logic.have(
        "serialise_i32((word((k : Num)) : Word[32])) == [word(k),word(0),word(0),word(0)]",
        seq([
          @logic.have("(k : Num) == 0 || k == 1 || k == 2", @int.asm_arith_tac),
          @tactics.first_x_assum(u => @tactics.strip_assume_tac(u)),
          arw([
            @wasm.thm("serialise_i32"),
            @words.thm("VAL_WORD"),
            @words.thm("DIMINDEX_32"),
            arith("4 == SUC(SUC(SUC(SUC(0))))"),
            @wasm.thm("le_bytes"),
          ]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @tactics.conv_tac(@words.word_reduce_conv),
          rw([]),
        ]),
      ),
      arw([]),
      sd_fact(
        "length_take",
        [sd_zero, "24"],
        seq([rw([@lists.thm("LENGTH_REPLICATE")]), @int.arith_tac]),
      ),
      @logic.have(
        "LENGTH(drop(24,\{sd_zero})) == 232",
        seq([rw([thm("length_drop"), @lists.thm("LENGTH_REPLICATE")]), @int.arith_tac]),
      ),
      @simp.pure_once_rewrite_tac(ths([@lists.thm("LIST_EQ")])),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @class.cond_cases_tac,
            arw([
              @lists.thm("LENGTH_APPEND"),
              thm("length_drop"),
              @lists.thm("LENGTH"),
              @lists.thm("LENGTH_REPLICATE"),
              thm("length_list_update"),
            ]),
            @int.arith_tac,
          ]),
          seq([
            @tactics.x_gen_tac(tm("(j : Num)")),
            @tactics.disch_tac,
            @logic.have(
              "(j : Num) < 256",
              seq([
                @tactics.first_x_assum(u => @tactics.mp_tac(u)),
                @class.cond_cases_tac,
                rw([@lists.thm("LENGTH_REPLICATE"), thm("length_list_update")]),
                @int.arith_tac,
              ]),
            ),
            @class.asm_cases_tac(tm("(j : Num) < 24")),
            @tactics.try_tac(
              @logic.solve(
                seq([
                  sd_fact(
                    "el_take",
                    [sd_zero, "24", "(j : Num)"],
                    seq([rw([@lists.thm("LENGTH_REPLICATE")]), @int.asm_arith_tac]),
                  ),
                  sd_fact("sd_init_el_rep", ["256", "(j : Num)", "(word(0) : Word[8])"], @int.asm_arith_tac),
                  sd_fact("el_list_update_other", [sd_zero, "24", "(j : Num)", "(word((k : Num)) : Word[8])"], @int.asm_arith_tac),
                  arw([@lists.thm("EL_APPEND")]),
                  @class.cond_cases_tac,
                  arw([]),
                ]),
              ),
            ),
            @tactics.thenl(
              @class.asm_cases_tac(tm("(j : Num) < 28")),
              @list.List([
                seq([
                  @logic.have(
                    "(j : Num) == 24 || j == 25 || j == 26 || j == 27",
                    @int.asm_arith_tac,
                  ),
                  @tactics.first_x_assum(u => @tactics.strip_assume_tac(u)),
                  arw([@lists.thm("EL_APPEND")]),
                  @tactics.conv_tac(@calc_num.num_reduce_conv),
                  rw([
                    @lists.thm("EL_APPEND"),
                    @lists.thm("LENGTH"),
                    arith("1 == SUC(0)"),
                    arith("2 == SUC(SUC(0))"),
                    arith("3 == SUC(SUC(SUC(0)))"),
                    @lists.thm("EL"),
                    @lists.thm("HD"),
                    @lists.thm("TL"),
                  ]),
                  @tactics.conv_tac(@calc_num.num_reduce_conv),
                  rw([@lists.thm("EL"), @lists.thm("HD"), @lists.thm("TL")]),
                  @tactics.thenl(
                    @class.cond_cases_tac,
                    @list.List([
                      seq([
                        sd_fact("sd_init_el_rep", ["256", "(j : Num)", "(word(0) : Word[8])"], @int.asm_arith_tac),
                        @tactics.first_assum(u => {
                          if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("(j : Num)")) {
                            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([u])))
                          } else {
                            @tactics.no_tac
                          }
                        }),
                        arw([]),
                      ]),
                      seq([
                        @tactics.try_tac(
                          @logic.solve(
                            seq([
                              sd_fact(
                                "el_list_update",
                                [sd_zero, "24", "(word((k : Num)) : Word[8])"],
                                seq([rw([@lists.thm("LENGTH_REPLICATE")]), @int.arith_tac]),
                              ),
                              arw([]),
                            ]),
                          ),
                        ),
                        sd_fact(
                          "el_list_update_other",
                          [sd_zero, "24", "(j : Num)", "(word((k : Num)) : Word[8])"],
                          @int.asm_arith_tac,
                        ),
                        sd_fact("sd_init_el_rep", ["256", "(j : Num)", "(word(0) : Word[8])"], @int.asm_arith_tac),
                        @tactics.first_assum(u => {
                          if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("(j : Num)")) {
                            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([u])))
                          } else {
                            @tactics.no_tac
                          }
                        }),
                        arw([]),
                      ]),
                    ]),
                  ),
                ]),
                seq([
                  @logic.have("!( (j : Num) < 24 ) && !( j - 24 < 4 )", @int.asm_arith_tac),
                  @logic.split_conjs(),
                  arw([@lists.thm("EL_APPEND"), @lists.thm("LENGTH")]),
                  @tactics.conv_tac(@calc_num.num_reduce_conv),
                  sd_fact(
                    "el_drop",
                    ["drop(24,\{sd_zero})", "4", "(j : Num)-24-4"],
                    @int.asm_arith_tac,
                  ),
                  sd_fact(
                    "el_drop",
                    [sd_zero, "24", "4+((j : Num)-24-4)"],
                    seq([rw([@lists.thm("LENGTH_REPLICATE")]), @int.asm_arith_tac]),
                  ),
                  sd_fact("sd_init_el_rep", ["256", "24+(4+((j : Num)-24-4))", "(word(0) : Word[8])"], @int.asm_arith_tac),
                  sd_fact("sd_init_el_rep", ["256", "(j : Num)", "(word(0) : Word[8])"], @int.asm_arith_tac),
                  sd_fact("el_list_update_other", [sd_zero, "24", "(j : Num)", "(word((k : Num)) : Word[8])"], @int.asm_arith_tac),
                  arw([]),
                  @class.cond_cases_tac,
                  arw([]),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  let bulk = @equal.beta_rule(
    at("st_memory_fill_nonempty", [
      p,
      "(x : Word[32])",
      "(k : Word[32])",
      "(v : List[Value])",
      "(lc : List[Value])",
      header,
      region([sd_len]),
    ]),
  )
  let rotate = @equal.once_depth_conv(@logic.focus_region(1))
  let positioned = @equal.conv_rule(
    @equal.rand_conv(
      @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(rotate))),
    ),
    bulk,
  )
  @logic.record("sd_fill_header", @bool.gen_all(positioned))
  let hyp = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "
  let a_pre = "(" +
    hyp +
    "args == \{values(sd_args)} && \{sd_check} && (\{pre})(gs,ms,h))"
  let b_post = "(" +
    hyp +
    "args == \{values(["FST("+arg+")"])} && (\{post})(gs,ms,h))"
  let end = @logic.body_post(b_post)
  let start = @logic.body_pre(a_pre, "args", "NIL")
  let goal = "∀ G : \{@logic.specs_ty}, " +
    mod_vars +
    vars +
    "∀ args : List[Value], " +
    "sl_triple_g(G,fs,tabs,inst,\{end},\{start},sd_init_body_code,\{end},[\{end}])"
  let z_inst = (k : Int) => {
    let th = @bool.mp(
      @bool.ispec(tm("\{k}"), zero_write),
      @int.arith_rule(tm("\{k} <= 2")),
    )
    @simp.rewrite_rule(ths([@calc_num.num_reduce_conv(tm("\{k} == 0"))]))(th)
  }
  let z_rws = [z_inst(0), z_inst(1), z_inst(2)]
  let after_if = "st(NIL,\{values(sd_args)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "!(val(\{len}) < 40960) && !(2 < val(\{f})) && (\{init_mem("sd_initial_for(\{f})")})(gs,ms,h))"
  let check = seq([
    @tactics.rule_assum_tac(t => {
      @equal.conv_rule(
        @words.word_reduce_conv,
        @simp.rewrite_rule(
          ths([
            thm("wasm_bool_zero"),
            thm("val_ult"),
            thm("val_ugt"),
            @arith.thm("GT"),
            thm("star_left_comm"),
          ]),
        )(t),
      )
    }),
    @tactics.conv_tac(@words.word_reduce_conv),
    @tactics.try_tac(
      @logic.solve(
        arw([
          thm("sd_init"),
          @pair.thm("FST"),
          @pair.thm("SND"),
          thm("star_left_comm"),
        ]),
      ),
    ),
    @tactics.try_tac(
      @logic.solve(
        seq([
          @logic.have(
            "\{f} == word(0) || \{f} == word(1) || \{f} == word(2)",
            seq([
              rw([@equal.gsym(@words.thm("VAL_EQ"))]),
              @tactics.conv_tac(@words.word_reduce_conv),
              @int.asm_arith_tac,
            ]),
          ),
          @tactics.first_x_assum(u => @tactics.strip_assume_tac(u)),
          @tactics.first_assum(u => {
            if @basics.is_eq(@kernel.concl(u)) &&
              @basics.aconv(@equal.lhs(@kernel.concl(u)), tm(f)) {
              seq([
                @tactics.rule_assum_tac(t => {
                  @equal.conv_rule(
                    @words.word_reduce_conv,
                    @simp.rewrite_rule(ths([u] + z_rws))(t),
                  )
                }),
                arw(
                  [u] +
                  z_rws +
                  [
                    thm("sd_initial_for"),
                    thm("sd_initial"),
                    thm("sd_initial_zlib"),
                    thm("sd_initial_gzip"),
                    thm("length_list_update"),
                    @lists.thm("LENGTH_REPLICATE"),
                    thm("star_left_comm"),
                  ],
                ),
              ])
            } else {
              @tactics.no_tac
            }
          }),
          @tactics.conv_tac(@words.word_reduce_conv),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          arw([]),
          @tactics.try_tac(@int.asm_arith_tac),
        ]),
      ),
    ),
    @tactics.try_tac(@int.asm_arith_tac),
  ])
  ignore(
    @logic.sym_prove(
      "sd_init_native",
      goal,
      [],
      Array::make(13, check),
      afters=[after_if],
      rules=@logic.step_rules + ["sd_header_byte", "sd_header_word", "sd_fill_header"],
      kind="theorem",
    ),
  )
}

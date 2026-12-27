// Arithmetic shared by the two bulk-copy arms.

///|
fn ts_orders() -> Unit raise {
  let bind = "∀ a : Num, ∀ b : Num, a < 2147483648 && b < 2147483648 → "
  let facts = seq([
    strip,
    tp_use(at("enc_std_small", ["(a : Num)"])),
    tp_use(at("enc_std_small", ["(b : Num)"])),
    arw([@words.thm("WORD_ILT"), @words.thm("WORD_IGT"), @int.thm("INT_GT")]),
    @int.asm_arith_tac,
  ])
  let _ = lemma(
    "se_signed_lt",
    bind + "(word_ilt((word(a) : Word[32]),word(b)) == (a < b))",
    facts,
  )
  let gt = lemma(
    "se_signed_gt",
    bind + "(word_igt((word(b) : Word[32]),word(a)) == (a < b))",
    facts,
  )
  let _ = lemma(
    "se_select_length",
    bind +
    "(if !word_igt((word(b) : Word[32]),word(a)) { word(b) } else { word(a) }) == word(se_min(a,b))",
    seq([
      gen,
      @tactics.disch_then(t => {
        seq([
          rw([@bool.mp(@bool.spec_all(gt), t), thm("se_min")]),
          @tactics.repeat_tac(@class.cond_cases_tac),
          arw([]),
          @tactics.try_tac(@tactics.ap_term_tac),
          @int.asm_arith_tac,
        ])
      }),
    ]),
  )
  let _ = lemma(
    "se_min_le",
    "∀ a : Num, ∀ b : Num, se_min(a,b) <= a && se_min(a,b) <= b && (a < b → se_min(a,b) == a) && (!(a < b) → se_min(a,b) == b)",
    seq([gen, rw([thm("se_min")]), @class.cond_cases_tac, @int.asm_arith_tac]),
  )
  let addr = "val(word_add(p,word(i)))"
  let _ = lemma(
    "se_slice_address",
    "∀ p : Word[32], ∀ i : Num, ∀ n : Num, ∀ xs : " +
    bs +
    ", " +
    "i < 2147483648 && val(p)+i+n <= 4294967296 && LENGTH(xs) == n → " +
    addr +
    " <= val(p)+i && pts(" +
    addr +
    ",xs) == pts(val(p)+i,xs)",
    seq([
      strip,
      @class.asm_cases_tac(tm("val(" + word("p") + ")+(i : Num) < 4294967296")),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              tp_use(at("enc_dest", [word("p"), "(i : Num)"])),
              arw([]),
              @int.asm_arith_tac,
            ]),
          ),
          seq([
            have(
              "(xs : " + bs + ") == NIL",
              seq([
                rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),
                @int.asm_arith_tac,
              ]),
            ),
            have(
              "val(" + word("p") + ")+(i : Num) == 4294967296",
              @int.asm_arith_tac,
            ),
            tp_use(at("zval", ["(i : Num)"])),
            arw([
              thm("pts_nil"),
              @words.thm("VAL_WORD_ADD"),
              @words.thm("DIMINDEX_32"),
            ]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn ts_infer(
  rule : @kernel.Thm,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  tx_apply(rule, seq([tx_assume(facts), @int.asm_arith_tac]))
}

///|
fn ts_num(s : String, facts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  tf_tac(tm(s), seq([tx_assume(facts), @int.asm_arith_tac]))
}

///|
fn ts_cell(frame : @kernel.Term, cells : Array[String]) -> @kernel.Term raise {
  let bind = tm(tp_fp + " => " + region(cells))
  @equal.rhs(@kernel.concl(se_beta()(@kernel.mk_comb(bind, frame))))
}

///|
fn ts_call(
  x : Tick,
  depth : Int32,
  call : Piece,
  from : @kernel.Term,
  until : @kernel.Term,
  params : Array[String],
  need : Array[@kernel.Thm],
  enter : @tactics.Tactic,
  leave : @tactics.Tactic,
) -> Piece raise {
  let go = seq([
    gen,
    @logic.beta_goal(),
    rw([thm("st")]),
    @tactics.disch_then(data => {
      let f = se_fields(data)
      seq([
        se_witness([values(params)]),
        rw([f[0], f[1], @lists.thm("APPEND")]),
        @tactics.assume_tac(@drule.match_mp(thm("se_contents_size"))(f[2])),
        @tactics.mp_tac(f[2]),
        rw([thm("se_contents")]),
        @logic.beta_goal(),
        @tactics.disch_tac,
        tx_assume(need),
        enter,
      ])
    }),
  ])
  let back = seq([
    gen,
    @logic.beta_goal(),
    rw([thm("st"), @lists.thm("APPEND")]),
    strip,
    @tactics.first(
      @list.List([
        @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
        seq([
          rw([thm("se_contents")]),
          @logic.beta_goal(),
          tx_assume(need),
          leave,
        ]),
      ]),
    ),
  ])
  tx_placed(call.switch_view(from, until, go, back), depth, x)
}

///|
fn Turn::spill(t : Turn, changes : Array[(Int32, String)]) -> Turn {
  let u = { ..t, tmp: t.tmp.copy(), }
  for i, k in se_spills {
    for change in changes {
      if k == change.0 {
        u.tmp[i] = word(change.1)
      }
    }
  }
  u
}

///|
fn ts_read(
  x : Tick,
  t : Turn,
  index : Int32,
  v : String,
  depth : Int32,
  prefix_ : Array[String],
) -> Piece raise {
  let params = [word("p"), word("word(" + (index * 4).to_string() + ")")]
  let vars = (params + [word(v)]).map(tm)
  let call = tf_call(
    "read",
    vars + [t.frame([index])],
    tm(values(t.registers())),
    prefix=prefix_,
  )
  tx_placed(
    call.switch_view(
      tx_st(t, prefix_ + params),
      tx_st(t, prefix_ + [v]),
      tf_pre(params),
      tf_post(),
    ),
    depth,
    x,
  )
}

///|
fn ts_len(i : Int32) -> String {
  "LENGTH(" + tv_parts[i] + ")"
}

///|
fn ts_arith(s : String, facts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  tf_tac(
    tm(s),
    seq([
      tx_assume(facts),
      arw([thm("length_drop"), @lists.thm("LENGTH_APPEND")]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn ts_take(
  list : String,
  k : String,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  tx_apply(
    at("length_take", [list, k]),
    seq([tx_assume(facts), rw([thm("length_drop")]), @int.asm_arith_tac]),
  )
}

///|
fn ts_split(
  list : String,
  ptr : String,
  k : String,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  tx_apply(
    at("se_input_split", [list, ptr, k]),
    seq([tx_assume(facts), rw([thm("length_drop")]), @int.asm_arith_tac]),
  )
}

///|
fn ts_bool(
  c : String,
  truth : Bool,
  facts : Array[@kernel.Thm],
  rules : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  tx_cond(
    c,
    truth,
    seq([
      tx_assume(facts),
      rw(rules),
      @class.cond_cases_tac,
      rw([]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn ts_copy_pre(more : Array[@kernel.Thm]) -> @tactics.Tactic {
  seq([
    @tactics.repeat_tac(@tactics.conj_tac),
    g => {
      if @logic.head_name(g.1) == "star" {
        tp_cells(more)(g)
      } else {
        seq([
          @tactics.try_tac(
            @tactics.first_x_assum(t => {
              if @logic.head_name(@kernel.concl(t)) == "star" {
                @tactics.all_tac
              } else {
                @tactics.no_tac
              }
            }),
          ),
          arw([]),
          @int.asm_arith_tac,
        ])(g)
      }
    },
  ])
}

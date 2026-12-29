// The Wasm mask applies after a 32-bit subtraction. The two wrap
// moduli are compatible because a full address space is 131072 windows.

///|
fn sd_ring_machine() -> Unit raise {
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let w = @words.thm
  let j = word("j")
  let d = word("d")
  let rs = "(rs : \{bs})"
  let h = "(h : \{bs})"
  let i = "(i : Num)"
  let mask = @bool.gen(
    tm(word("x")),
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      at("val_low_mask", [word("x"), "15"]),
    ),
  )
  let quotient = (choices : Array[String]) => {
    seq([
      @tactics.match_mp_tac(@arith.thm("MOD_UNIQ")),
      @tactics.first(
        @list.List(
          choices.map(q => {
            @logic.solve(seq([@tactics.exists_tac(tm(q)), @int.asm_arith_tac]))
          }),
        ),
      ),
    ])
  }
  let _ = lemma(
    "sd_ring_index",
    "∀ j : Word[32], ∀ d : Word[32], val(j) < 32768 && 1 <= val(d) && val(d) <= 32768 → " +
    "val(word_and(word_sub(j,d),word(32767))) == ring_slot(val(j),val(d)-1)",
    seq([
      strip,
      rw([mask, w("VAL_WORD_SUB_CASES"), w("DIMINDEX_32"), thm("ring_slot")]),
      calc,
      @tactics.repeat_tac(seq([@class.cond_cases_tac, rw([])])),
      quotient(["0", "131071"]),
    ]),
  )
  let _ = lemma(
    "sd_ring_advance",
    "∀ j : Word[32], val(j) < 32768 → val(word_and(word_add(j,word(1)),word(32767))) == ring_next(val(j))",
    seq([
      strip,
      @logic.have(
        "val(word_add(\{j},word(1))) == val(\{j})+1",
        seq([
          @tactics.mp_tac(at("val_add_nowrap", [j, word("word(1)")])),
          rw([w("VAL_WORD_1")]),
          @int.asm_arith_tac,
        ]),
      ),
      arw([mask, thm("ring_next")]),
      @class.cond_cases_tac,
      quotient(["0", "1"]),
    ]),
  )
  def("sd_slots", "sd_slots(\{rs},\{i}) == EL(i,rs)")
  let _ = lemma(
    "sd_ring_store",
    "∀ rs : \{bs}, ∀ i : Num, ∀ b : Word[8], i < LENGTH(rs) → sd_slots(list_update(rs,i,b)) == ring_push(sd_slots(rs),i,b)",
    seq([
      strip,
      rw([@class.thm("FUN_EQ_THM")]),
      @tactics.x_gen_tac(tm("(k : Num)")),
      rw([thm("sd_slots"), thm("ring_push")]),
      @class.cond_cases_tac,
      @simp.asm_simp_tac(
        ths([thm("el_list_update"), thm("el_list_update_other")]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_ring_fetch",
    "∀ rs : \{bs}, ∀ j : Word[32], ∀ d : Word[32], ∀ x : Word[32], ∀ h : \{bs}, " +
    "ring_tracks(sd_slots(rs),val(j),h) && 1 <= val(d) && val(d) <= LENGTH(h) && val(d) <= 32768 → " +
    "(word_zx(sd_emit_byte(rs,j,d,x)) : Word[8]) == EL(val(d)-1,h)",
    seq([
      strip,
      @logic.have(
        "!(\{d} == word(0))",
        seq([
          rw([@equal.gsym(w("VAL_EQ")), w("VAL_WORD_0")]),
          @int.asm_arith_tac,
        ]),
      ),
      @logic.have(
        "val(\{j}) < 32768",
        seq([
          @tactics.undisch_tac(
            tm("ring_tracks(sd_slots(\{rs}),val(\{j}),\{h})"),
          ),
          rw([thm("ring_tracks")]),
          strip,
          arw([]),
        ]),
      ),
      @tactics.mp_tac(
        at("ring_read_history", ["sd_slots(\{rs})", "val(\{j})", h, "val(\{d})"]),
      ),
      arw([
        thm("sd_emit_byte"),
        thm("ring_read"),
        thm("sd_slots"),
        thm("byte_roundtrip"),
      ]),
      @simp.asm_simp_tac(ths([thm("sd_ring_index")])),
    ]),
    kind="theorem",
  )
}

///|
fn sd_match_output() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let i = word("i")
  let j = word("j")
  let d = word("d")
  let x = word("x")
  let rs = "(rs : \{bs})"
  let h = "(h : \{bs})"
  let seed = "(seed : \{bs})"
  let pre = "(pre : \{bs})"
  let ys = "(ys : \{bs})"
  let tail = "(tail : \{bs})"
  let n = "(n : Num)"
  let hist = "APPEND(\{h},REVERSE(\{seed}))"
  let byte = "EL(val(\{d})-1,\{hist})"
  let inc = "word_add(\{i},word(1))"
  let pos = "word_and(word_add(\{j},word(1)),word(32767))"
  let rs1 = "list_update(\{rs},val(\{j}),\{byte})"
  let x1 = "sd_emit_byte(\{rs},\{j},\{d},\{x})"
  let _ = lemma(
    "sd_ring_suc",
    "∀ p : Num, ∀ n : Num, p < 32768 → MOD(ring_next(p)+n,32768) == MOD(p+SUC(n),32768)",
    seq([
      strip,
      rw([thm("ring_next")]),
      @class.cond_cases_tac,
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              arw([
                arith("∀ n : Num, 0+n == n && 32767+SUC(n) == 1*32768+n"),
                a("MOD_MULT_ADD"),
              ]),
            ]),
          ),
          rw([arith("∀ p : Num, ∀ n : Num, SUC(p)+n == p+SUC(n)")]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_head_byte",
    "∀ ys : \{bs}, ∀ n : Num, SUC(n) <= LENGTH(ys) → (∃ b : Word[8], ∃ tail : \{bs}, ys == CONS(b,tail) && n <= LENGTH(tail))",
    seq([
      strip,
      sd_fact("nonempty_cons", [ys], @int.asm_arith_tac),
      @logic.subst_only("ys"),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([l("LENGTH")]))),
      rw([l("CONS_11")]),
      @meson.asm_meson_tac(
        ths([arith("∀ n : Num, ∀ m : Num, SUC(n) <= SUC(m) → n <= m")]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_ring_head",
    "∀ rs : \{bs}, ∀ j : Word[32], ∀ h : \{bs}, ring_tracks(sd_slots(rs),val(j),h) → val(j) < 32768",
    seq([rw([thm("ring_tracks")]), strip, arw([])]),
  )
  let lc = [l("LENGTH"), l("LENGTH_APPEND"), l("LENGTH_REVERSE")]
  let steps = [thm("sd_ring_store"), thm("sd_ring_advance"), thm("sd_ring_suc")]
  let run = "sd_emit_run(n,i,j,d,x,rs,APPEND(pre,ys))"
  let copied = "seed_copy(n,val(d),h,seed)"
  let base = seq([
    strip,
    sd_fact("sd_ring_head", [rs, j, hist], arw([])),
    @simp.asm_simp_tac(
      ths([
        thm("sd_emit_run"),
        thm("seed_copy_step"),
        @pair.thm("FST"),
        @pair.thm("SND"),
        a("ADD_CLAUSES"),
        a("MOD_LT"),
      ]),
    ),
    sd_witness(["(NIL : \{bs})"]),
    arw([l("LENGTH"), l("APPEND"), l("REVERSE"), @wasm.thm("drop")]),
  ])
  let next = [
    rs1,
    inc,
    pos,
    d,
    x1,
    "CONS(\{byte},\{h})",
    seed,
    "APPEND(\{pre},[\{byte}])",
    tail,
  ]
  let prep = seq([
    gen,
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    sd_fact("sd_head_byte", [ys, n], arw([])),
    @logic.subst_only("ys"),
    sd_fact("sd_ring_head", [rs, j, hist], arw([])),
    sd_fact("sd_ring_fetch", [rs, j, d, x, hist], arw(lc)),
    sd_fact(
      "ring_push_tracks",
      ["sd_slots(\{rs})", "val(\{j})", hist, byte],
      arw([]),
    ),
    @logic.have(
      "val(\{inc}) == LENGTH(\{pre})+1",
      seq([
        @tactics.mp_tac(at("val_add_nowrap", [i, word("word(1)")])),
        rw([@words.thm("VAL_WORD_1")]),
        @int.asm_arith_tac,
      ]),
    ),
    @tactics.first_assum(t => {
      @tactics.mp_tac(@bool.ispecl(@list.List(next.map(tm)), t))
    }),
  ])
  let guards = seq([
    @simp.asm_simp_tac(
      ths(steps + lc + [thm("length_list_update"), l("APPEND")]),
    ),
    @int.asm_arith_tac,
  ])
  let result = seq([
    @simp.asm_simp_tac(
      ths([
        thm("sd_emit_run"),
        thm("seed_copy_step"),
        thm("copy_one"),
        thm("list_update_split"),
        @wasm.thm("drop"),
        l("APPEND"),
        @equal.gsym(l("APPEND_ASSOC")),
        thm("sd_ring_advance"),
        thm("sd_ring_suc"),
      ]),
    ),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    sd_witness(["CONS(\{byte},(z : \{bs}))"]),
    arw([l("LENGTH"), l("REVERSE"), @equal.gsym(l("APPEND_ASSOC")), l("APPEND")]),
  ])
  let _ = lemma(
    "sd_emit_match",
    "∀ n : Num, ∀ rs : \{bs}, ∀ i : Word[32], ∀ j : Word[32], ∀ d : Word[32], ∀ x : Word[32], " +
    "∀ h : \{bs}, ∀ seed : \{bs}, ∀ pre : \{bs}, ∀ ys : \{bs}, " +
    "LENGTH(rs) == 32768 && val(i) == LENGTH(pre) && LENGTH(pre)+n < 4294967296 && n <= LENGTH(ys) && " +
    "ring_tracks(sd_slots(rs),val(j),APPEND(h,REVERSE(seed))) && 1 <= val(d) && val(d) <= 32768 && val(d) <= LENGTH(h)+LENGTH(seed) → " +
    "LENGTH(FST(\{run})) == 32768 && ring_tracks(sd_slots(FST(\{run})),MOD(val(j)+n,32768),APPEND(\{copied},REVERSE(seed))) && " +
    "(∃ z : \{bs}, LENGTH(z) == n && \{copied} == APPEND(REVERSE(z),h) && SND(\{run}) == APPEND(pre,APPEND(z,drop(n,ys))))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        base,
        seq([
          prep,
          @tactics.thenl(@tactics.ants_tac, @list.List([guards, result])),
        ]),
      ]),
    ),
    kind="theorem",
  )
}

///|
fn sd_literal_output() -> Unit raise {
  let rs = "(rs : \{bs})"
  let j = word("j")
  let run = "sd_emit_run(1,i,j,word(0),x,rs,APPEND(pre,CONS(old,tail)))"
  let byte = "(word_zx((x : Word[32])) : Word[8])"
  let _ = lemma(
    "sd_emit_literal",
    "∀ rs : \{bs}, ∀ i : Word[32], ∀ j : Word[32], ∀ x : Word[32], ∀ h : \{bs}, ∀ pre : \{bs}, ∀ old : Word[8], ∀ tail : \{bs}, " +
    "LENGTH(rs) == 32768 && val(i) == LENGTH(pre) && ring_tracks(sd_slots(rs),val(j),h) → " +
    "LENGTH(FST(\{run})) == 32768 && ring_tracks(sd_slots(FST(\{run})),ring_next(val(j)),CONS(word_zx(x),h)) && " +
    "SND(\{run}) == APPEND(pre,CONS(word_zx(x),tail))",
    seq([
      strip,
      sd_fact("sd_ring_head", [rs, j, "(h : \{bs})"], arw([])),
      sd_fact(
        "ring_push_tracks",
        ["sd_slots(\{rs})", "val(\{j})", "(h : \{bs})", byte],
        arw([]),
      ),
      rw([
        arith("1 == SUC(0)"),
        thm("sd_emit_run"),
        thm("sd_emit_byte"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
      @simp.asm_simp_tac(
        ths([
          thm("length_list_update"),
          thm("list_update_split"),
          thm("sd_ring_store"),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

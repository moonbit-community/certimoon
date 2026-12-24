// The emitter overwrites a bounded slice. Its postcondition describes
// both aliases of the result, in forward order at the destination and
// reverse order in the history window.

///|
fn sd_ring_one() -> Unit raise {
  let _ = lemma(
    "sd_ring_one",
    "∀ p : Num, p < 32768 → MOD(p+1,32768) == ring_next(p)",
    seq([
      strip,
      sd_fact("sd_end_position", ["(p : Num)", "1"], @int.asm_arith_tac),
      arw([thm("ring_next")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_buffer_one() -> Unit raise {
  let pre = "(pre : \{bs})"
  let ys = "(ys : \{bs})"
  let rs = "(rs : \{bs})"
  let h = "(h : \{bs})"
  let i = word("i")
  let j = word("j")
  let x = word("x")
  let run = "sd_emit_run(1,\{i},\{j},word(0),\{x},\{rs},APPEND(\{pre},\{ys}))"
  let byte = "(word(val(\{x})) : Word[8])"
  let _ = lemma(
    "sd_buffer_one",
    "∀ rs : \{bs}, ∀ h : \{bs}, ∀ pre : \{bs}, ∀ ys : \{bs}, ∀ i : Word[32], ∀ j : Word[32], ∀ x : Word[32], " +
    "LENGTH(rs) == 32768 && val(i) == LENGTH(pre) && ring_tracks(sd_slots(rs),val(j),h) && 1 <= LENGTH(ys) && val(j) < 32768 → " +
    "LENGTH(FST(\{run})) == 32768 && ring_tracks(sd_slots(FST(\{run})),MOD(val(j)+1,32768),CONS(\{byte},h)) && SND(\{run}) == APPEND(pre,CONS(\{byte},drop(1,ys)))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.mp_tac(@bool.ispec(tm(ys), @lists.thm("list_CASES"))),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.undisch_tac(tm("1 <= LENGTH(\{ys})")),
            arw([@lists.thm("LENGTH")]),
            @int.arith_tac,
          ]),
        ),
      ),
      @logic.subst_only("ys"),
      sd_fact("sd_ring_one", ["val(\{j})"], arw([])),
      @tactics.mp_tac(
        at("sd_emit_literal", [
          rs,
          i,
          j,
          x,
          h,
          pre,
          "(h' : Word[8])",
          "(t : \{bs})",
        ]),
      ),
      arw([@words.thm("word_zx"), @wasm.thm("drop"), arith("1 == SUC(0)")]),
    ]),
  )
}

///|
fn sd_dest_parts() -> (String, String) {
  let dest = "(dst0 : \{bs})"
  let off = "val(\{word("off")})"
  let y = "(y : \{bs})"
  ("APPEND(take(\{off},\{dest}),\{y})", "drop(\{off}+LENGTH(\{y}),\{dest})")
}

///|
fn sd_destination() -> Unit raise {
  let (pre, ys) = sd_dest_parts()
  let k = "(k : Num)"
  let dest = "(dst0 : \{bs})"
  let off = word("off")
  let _ = lemma(
    "sd_destination",
    "∀ dst0 : \{bs}, ∀ y : \{bs}, ∀ off : Word[32], ∀ c4 : Word[32], ∀ k : Num, " +
    "LENGTH(dst0) < 2147483648 && val(c4) == LENGTH(y) && val(off)+LENGTH(y)+k <= LENGTH(dst0) → " +
    "val(word_add(off,c4)) == LENGTH(\{pre}) && LENGTH(\{pre})+\{k} < 4294967296 && \{k} <= LENGTH(\{ys})",
    seq([
      strip,
      @logic.have("val(\{off}) <= LENGTH(\{dest})", @int.asm_arith_tac),
      sd_fact("val_add_nowrap", [off, word("c4")], @int.asm_arith_tac),
      @simp.asm_simp_tac(
        ths([
          @lists.thm("LENGTH_APPEND"),
          thm("length_take"),
          thm("length_drop"),
        ]),
      ),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_emit_result(lit : Bool) -> Unit raise {
  let l = @lists.thm
  let (pre, ys) = sd_dest_parts()
  let i = "word_add(\{word("off")},\{word("c4")})"
  let j = word("c60")
  let d = word(if lit { "word(0)" } else { "c84" })
  let x = word(if lit { "c112" } else { "word(0)" })
  let k = if lit { "1" } else { "(k : Num)" }
  let y = "(y : \{bs})"
  let out = "(out : \{bs})"
  let seed = "(seed : \{bs})"
  let h = "APPEND(REVERSE(\{out}),REVERSE(\{seed}))"
  let ring = "(ring : \{bs})"
  let buf = sd_dst_image(y)
  let b = if lit { "[(word(val(\{x})) : Word[8])]" } else { "(b : \{bs})" }
  let run = "sd_emit_run(\{k},\{i},\{j},\{d},\{x},\{ring},\{buf})"
  let need = if lit {
    ""
  } else {
    " && 1 <= val(\{d}) && val(\{d}) <= 32768 && val(\{d}) <= LENGTH(\{out})+LENGTH(\{seed})"
  }
  let copy = if lit {
    ""
  } else {
    " && seed_copy(LENGTH(\{b}),val(\{d}),REVERSE(\{out}),\{seed}) == REVERSE(APPEND(out,b))"
  }
  let post = "LENGTH(\{b}) == \{k} && SND(\{run}) == \{sd_dst_image("APPEND(\{y},\{b})")} && " +
    "ring_tracks(sd_slots(FST(\{run})),MOD(val(\{j})+\{k},32768),APPEND(REVERSE(APPEND(\{out},\{b})),REVERSE(\{seed})))\{copy}"
  let claim = "LENGTH((dst0 : \{bs})) < 2147483648 && val(\{word("c4")}) == LENGTH(\{y}) && val(\{word("off")})+LENGTH(y)+\{k} <= LENGTH(dst0) && " +
    "val(\{j}) < 32768 && LENGTH(\{ring}) == 32768 && ring_tracks(sd_slots(ring),val(c60),\{h})\{need} → LENGTH(FST(\{run})) == 32768 && " +
    (if lit { post } else { "(∃ b : \{bs}, \{post})" })
  let dest = sd_fact(
    "sd_destination",
    ["(dst0 : \{bs})", y, word("off"), word("c4"), k],
    arw([]),
  )
  let emit = if lit {
    sd_fact("sd_buffer_one", [ring, h, pre, ys, i, j, x], arw([]))
  } else {
    sd_fact(
      "sd_emit_match",
      [k, ring, i, j, d, x, "REVERSE(\{out})", seed, pre, ys],
      arw([l("LENGTH_REVERSE")]),
    )
  }
  let norm = [
    l("APPEND_ASSOC"),
    l("LENGTH_APPEND"),
    l("REVERSE_APPEND"),
    thm("sd_drop_twice"),
    @arith.thm("ADD_ASSOC"),
  ]
  let finish = if lit {
    seq([
      arw(
        norm +
        [
          l("LENGTH"),
          l("REVERSE"),
          l("APPEND"),
          l("APPEND_NIL"),
          arith("SUC(0) == 1"),
        ],
      ),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(
          ths(norm + [@wasm.thm("drop"), arith("1 == SUC(0)")]),
        ),
      ),
      arw([
        arith("1 == SUC(0)"),
        @wasm.thm("drop"),
        l("APPEND"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      rw([@equal.gsym(l("APPEND_ASSOC")), l("APPEND")]),
    ])
  } else {
    seq([
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([arw(norm), sd_witness(["(z : \{bs})"])]),
      ),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths(norm))),
      arw(norm),
      @logic.use_eqs(t => @logic.eq_of(t, "seed_copy")),
      arw(norm),
    ])
  }
  sd_all(
    if lit {
      "sd_buffer_literal"
    } else {
      "sd_buffer_match"
    },
    claim,
    seq([gen, @tactics.disch_tac, @logic.split_conjs(), dest, emit, finish]),
  )
}

///|
fn sd_buffer_literal() -> Unit raise {
  sd_emit_result(true)
}

///|
fn sd_buffer_match() -> Unit raise {
  sd_emit_result(false)
}

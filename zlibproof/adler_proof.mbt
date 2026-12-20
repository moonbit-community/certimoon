///|
fn prove_adler_math() -> Unit raise {
  let _ = lemma(
    "adler_byte",
    "∀ xs : \{bs}, ∀ a : Num, ∀ b : Num, ∀ x : Word[8], adler_chunk(xs,1,0) == (MOD(a,65521),MOD(b,65521)) → adler_chunk(APPEND(xs,[x]),1,0) == (MOD(a + val(x),65521), MOD(b + (a + val(x)),65521))",
    seq([
      strip(),
      have(
        "MOD(val((x : Word[8])),65521) == val(x)",
        seq([
          @tactics.match_mp_tac(@arith.thm("MOD_LT")),
          @tactics.mp_tac(at("val_byte_bound", ["(x : Word[8])"])),
          @int.arith_tac,
        ]),
      ),
      arw([
        thm("adler_chunk_append"),
        thm("adler_chunk"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([tm("(a : Num)"), tm("val((x : Word[8]))"), tm("65521")]),
          @arith.thm("MOD_ADD_MOD"),
        ),
      ),
      arw([]),
      @tactics.disch_then(t => seq([rw([t]), rw([@arith.thm("MOD_ADD_MOD")])])),
    ]),
  )
  def("adler_bound", "adler_bound(k) == 65520 * (k+1) + DIV(255*k*(k+1),2)")
  let _ = lemma(
    "adler_bound_step",
    "∀ k : Num, adler_bound(k+1) == adler_bound(k) + (65520 + 255*(k+1))",
    seq([
      gen(),
      rw([
        thm("adler_bound"),
        arith("∀ k : Num, 255*(k+1)*(k+1+1) == 2*(255*(k+1)) + 255*k*(k+1)"),
      ]),
      asimp([@arith.thm("DIV_MULT_ADD"), arith("!(2 == 0)")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "adler_byte_bound",
    "∀ a : Num, ∀ b : Num, ∀ k : Num, ∀ x : Word[8], a <= 65520 + 255*k && b <= adler_bound(k) && k < 5552 → a + val(x) <= 65520 + 255*(k+1) && b + (a + val(x)) <= adler_bound(k+1) && a + val(x) < 4294967296 && b + (a + val(x)) < 4294967296",
    seq([
      strip(),
      @tactics.mp_tac(at("val_byte_bound", ["(x : Word[8])"])),
      @tactics.mp_tac(at("adler_nmax_bound", ["(k : Num)+1"])),
      rw([@equal.gsym(thm("adler_bound")), thm("adler_bound_step")]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn prove_adler_cursor() -> Unit raise {
  def(
    "adler_at",
    "adler_at((out : \{bs}),i,a,b) == (i <= LENGTH(out) && a < 65521 && b < 65521 && (∃ ys : \{bs}, ∃ zs : \{bs}, APPEND(ys,zs) == out && LENGTH(ys) == i && adler_chunk(ys,1,0) == (a,b)))",
  )
  def(
    "adler_deferred", "adler_deferred(out,i,k,a,b) == (adler_at(out,i,MOD(a,65521),MOD(b,65521)) && k <= 5552 && a <= 65520 + 255*k && b <= adler_bound(k) && a < 4294967296 && b < 4294967296)",
  )
  let _ = lemma(
    "adler_start",
    "∀ out : \{bs}, adler_at(out,0,1,0)",
    seq([
      gen(),
      rw([thm("adler_at"), @arith.thm("LE_0")]),
      calc(),
      rw([]),
      exs(["(NIL : \{bs})", "(out : \{bs})"]),
      rw([@lists.thm("APPEND"), @lists.thm("LENGTH"), thm("adler_chunk")]),
    ]),
  )
  let _ = lemma(
    "adler_enter",
    "∀ out : \{bs}, ∀ i : Num, ∀ a : Num, ∀ b : Num, adler_at(out,i,a,b) → adler_deferred(out,i,0,a,b)",
    seq([
      gen(),
      @tactics.disch_tac,
      rw([thm("adler_deferred"), thm("adler_bound")]),
      calc(),
      @tactics.first_assum(t => {
        @tactics.mp_tac(@simp.rewrite_rule(ths([thm("adler_at")]))(t))
      }),
      strip(),
      asimp([@arith.thm("MOD_LT")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "adler_next",
    "∀ out : \{bs}, ∀ i : Num, ∀ a : Num, ∀ b : Num, ∀ k : Num, adler_deferred(out,i,k,a,b) && k < 5552 && i < LENGTH(out) → adler_deferred(out,i+1,k+1,a+val(EL(i,out)),b+(a+val(EL(i,out))))",
    seq([
      gen(),
      rw([thm("adler_deferred"), thm("adler_at")]),
      strip(),
      @tactics.mp_tac(
        at("adler_byte_bound", [
          "(a : Num)",
          "(b : Num)",
          "(k : Num)",
          "EL((i : Num),(out : \{bs}))",
        ]),
      ),
      arw([]),
      strip(),
      asimp([@arith.thm("MOD_LT_EQ"), arith("!(65521 == 0)")]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(solve(@int.asm_arith_tac)),
      @logic.subst_only("out"),
      @logic.subst_only("i"),
      have(
        "∃ x0 : Word[8], ∃ tail : \{bs}, (zs : \{bs}) == CONS(x0,tail)",
        seq([
          @tactics.match_mp_tac(thm("nonempty_cons")),
          both([@lists.thm("LENGTH_APPEND")]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
      @logic.subst_only("zs"),
      exs(["APPEND((ys : \{bs}),[(x0 : Word[8])])", "(tail : \{bs})"]),
      rw([
        @equal.gsym(@lists.thm("APPEND_ASSOC")),
        @lists.thm("APPEND"),
        @lists.thm("LENGTH_APPEND"),
        @lists.thm("LENGTH"),
        thm("el_split"),
      ]),
      calc(),
      rw([]),
      @tactics.match_mp_tac(thm("adler_byte")),
      arw([]),
    ]),
  )
  let _ = lemma(
    "adler_end",
    "∀ out : \{bs}, ∀ i : Num, ∀ a : Num, ∀ b : Num, adler_at(out,i,a,b) && LENGTH(out) <= i → i == LENGTH(out) && adler32(out) == 65536*b+a",
    seq([
      rw([thm("adler_at")]),
      strip(),
      @logic.subst_only("out"),
      both([@lists.thm("LENGTH_APPEND")]),
      have("LENGTH((zs : \{bs})) == 0", @int.asm_arith_tac),
      @tactics.pop_assum(t => {
        @tactics.subst1_tac(
          @simp.rewrite_rule(ths([@lists.thm("LENGTH_EQ_NIL")]))(t),
        )
      }),
      arw([
        @lists.thm("LENGTH"),
        @arith.thm("ADD_CLAUSES"),
        @lists.thm("APPEND_NIL"),
        thm("adler32"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
    ]),
  )
}

///|
let adler_vars : String = "∀ dst : Word[32], ∀ work : Word[32], ∀ out : List[Word[8]], ∀ tag : Word[32], ∀ upper : Num, ∀ zfact : Bool, ∀ fp : \{rty}, "

///|
let adler_mem : String = "star(pts(val((dst : Word[32])),(out : List[Word[8]])),star(\{cell("work",4,"tag")},\{frame}))"

///|
let adler_limits : String = "(zfact : Bool) && LENGTH((out : List[Word[8]])) <= (upper : Num) && LENGTH((out : List[Word[8]])) < 2147483648 && val((dst : Word[32])) + LENGTH(out) <= 4294967296"

///|
fn adler_state(inner : Bool, rank : String) -> String {
  let k = if inner { "k" } else { "0" }
  let count = if inner { "∃ k : Num, " } else { "" }
  let fact = if inner {
    "adler_deferred(out,i,k,a,b) && LENGTH(out)-i+k == (outer : Num)"
  } else {
    "adler_at(out,i,a,b)"
  }
  let regs = [
    "dst",
    "word(LENGTH(out))",
    "work",
    "word(a)",
    "word(i)",
    "word(b)",
    "word(\{k})",
  ]
  state_lambda +
  "vs == NIL && (∃ i : Num, ∃ a : Num, ∃ b : Num, \{count}\{adler_limits} && \{fact} && \{rank} && lc == \{values(regs)} && \{adler_mem}(h))"
}

///|
fn prove_finish_loops() -> Fragment raise {
  let f = finish_spec()
  let pre = body_pre("(\{f.pre})", "args", f.zeros())
  let post = body_post("(\{f.post})")
  let code = @wasm.code_of_wat(zlib_func_1_wat)
  let (init, outer, finish) = split_loop(code)
  let (_, inner, reduce) = split_loop(outer)
  let ib = adler_state(true, "5552-k < r")
  let ob = adler_state(false, "LENGTH(out)-i < outer")
  let before = adler_state(true, "5552-k == r")
  let after = adler_state(true, "!(k < 5552 && i < LENGTH(out))")
  let vars = adler_vars + "∀ rp : \{sassn}, ∀ outer : Num, "
  let body = fragment(
    "adler_byte_body",
    vars + "∀ r : Num, ",
    "rp",
    before,
    @basics.dest_list(inner).to_array(),
    after,
    "[\{ib},\{ob},rp]",
    adler_vcs(),
  )
  let start = adler_state(false, "LENGTH(out)-i == (outer : Num)")
  let bytes = body.ranked(
    "adler_byte_loop",
    "r",
    "5552",
    start,
    adler_rank(true, false),
    adler_rank(true, true),
  )
  let complete = adler_state(false, "LENGTH(out) <= i")
  let rem = seq([val_words_tac(), @int.asm_arith_tac])
  let reduced_vc = seq([
    adler_facts(),
    exs(["(i : Num)", "MOD((a : Num),65521)", "MOD((b : Num),65521)"]),
    asimp([thm("zmod")]),
    @int.asm_arith_tac,
  ])
  let reduced = fragment(
    "adler_reduce",
    vars,
    "rp",
    after,
    reduce,
    complete,
    "[\{ob},rp]",
    [rem, rem, reduced_vc, reduced_vc],
  )
  let first = adler_state(false, "LENGTH(out)-i < upper+1")
  let chunks = bytes
    .then_(reduced)
    .ranked(
      "adler_chunks",
      "outer",
      "(upper : Num)",
      first,
      adler_rank(false, false),
      adler_rank(false, true),
    )
  let start_vc = seq([
    exs(["0", "1", "0"]),
    rw([thm("adler_start"), @arith.thm("SUB_0")]),
    @int.asm_arith_tac,
  ])
  let init = fragment(
    "adler_init",
    adler_vars + "∀ rp : \{sassn}, ∀ args : List[Value], ",
    "rp",
    pre,
    init,
    first,
    "[rp]",
    [start_vc],
  )
  let finish_vc = seq([
    @tactics.mp_tac(
      at("adler_end", ["(out : \{bs})", "(i : Num)", "(a : Num)", "(b : Num)"]),
    ),
    arw([]),
    strip(),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("adler_at")]))),
    @logic.split_conjs(),
    asimp([thm("adler_pack"), thm("wasm_bool_zero"), thm("zcheck")]),
    @class.cond_cases_tac,
    arw([]),
  ])
  let finish = fragment(
    "adler_compare",
    adler_vars + "∀ rp : \{sassn}, ",
    "rp",
    complete,
    finish,
    post,
    "[rp]",
    [finish_vc],
    rules=["zselect"] + @logic.step_rules,
    rws=star_rules(),
  )
  init.then_(chunks).then_(finish)
}

///|
fn adler_facts() -> @tactics.Tactic raise {
  seq([
    @tactics.first_assum(t => {
      if @logic.head_name(@kernel.concl(t)) != "adler_deferred" {
        return @tactics.no_tac
      }
      @tactics.strip_assume_tac(
        @simp.rewrite_rule(ths([thm("adler_deferred")]))(t),
      )
    }),
    @tactics.first_assum(t => {
      if @logic.head_name(@kernel.concl(t)) != "adler_at" {
        return @tactics.no_tac
      }
      @tactics.assume_tac(
        @bool.conjunct1(@simp.rewrite_rule(ths([thm("adler_at")]))(t)),
      )
    }),
    both([
      thm("zand_bool"),
      thm("val_ult"),
      thm("val_ugt"),
      arith("∀ x : Num, ∀ y : Num, (x > y) == (y < x)"),
    ]),
    val_words_tac(),
    @logic.split_conjs(),
  ])
}

///|
fn adler_vcs() -> Array[@tactics.Tactic] raise {
  let facts = adler_facts()
  let a = "(a : Num)+val(EL((i : Num),(out : \{bs})))"
  let next = seq([
    facts,
    exs(["(i : Num)+1", a, "(b : Num)+(\{a})", "(k : Num)+1"]),
    rw([@words.thm("word_zx"), @equal.gsym(@words.thm("WORD_ADD"))]),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(
      @list.List([
        solve(seq([@tactics.match_mp_tac(thm("adler_next")), arw([])])),
        @int.asm_arith_tac,
      ]),
    ),
  ])
  let done = seq([
    facts,
    exs(["(i : Num)", "(a : Num)", "(b : Num)", "(k : Num)"]),
    arw([]),
  ])
  [seq([facts, @int.asm_arith_tac]), next, done]
}

///|
fn adler_rank(inner : Bool, enter : Bool) -> @tactics.Tactic raise {
  let r = if inner {
    "5552-(k : Num)"
  } else {
    "LENGTH((out : \{bs}))-(i : Num)"
  }
  let vals = ["(i : Num)", "(a : Num)", "(b : Num)"]
  if inner {
    vals.push(if enter { "0" } else { "(k : Num)" })
  }
  seq([
    strip(),
    arw([]),
    @tactics.exists_tac(tm(if inner && enter { "5552" } else { r })),
    @tactics.conj_tac,
    @tactics.first(
      @list.List([
        solve(@int.asm_arith_tac),
        seq([
          exs(vals),
          arw([@arith.thm("ADD_CLAUSES")]),
          calc(),
          asimp([thm("adler_enter")]),
        ]),
      ]),
    ),
  ])
}

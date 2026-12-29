///|
fn prove_adler_math() -> Unit raise {
  let shifted = @equal.conv_rule(@calc_num.num_reduce_conv,
    @simp.rewrite_rule(ths([@words.thm("VAL_WORD"),@words.thm("DIMINDEX_32")]))(
      at("val_jushr",["(x : Word[32])","(word(16) : Word[32])"])))
  let _ = lemma(
    "adler_init_words",
    "∀ x : Word[32], word_umod(word_and(x,word(65535)),word(65521)) == word(adler_lo(val(x))) && word_umod(word_jushr(x,word(16)),word(65521)) == word(adler_hi(val(x)))",
    seq([
      gen(),@tactics.mp_tac(shifted),rw([]),strip(),arw([@words.thm("word_umod"),@words.thm("modular"),thm("adler_zmask_65535"),thm("val_jushr"),
        @words.thm("VAL_WORD"),@words.thm("DIMINDEX_32"),thm("adler_lo"),thm("adler_hi")]),
      calc(),rw([]),
    ]),
  )
  let _ = lemma(
    "adler_byte",
    "∀ adler : Word[32], ∀ xs : \{bs}, ∀ a : Num, ∀ b : Num, ∀ x : Word[8], adler_chunk(xs,adler_lo(val(adler)),adler_hi(val(adler))) == (MOD(a,65521),MOD(b,65521)) → adler_chunk(APPEND(xs,[x]),adler_lo(val(adler)),adler_hi(val(adler))) == (MOD(a + val(x),65521), MOD(b + (a + val(x)),65521))",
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
    "adler_at((adler : Word[32]),(out : \{bs}),i,a,b) == (i <= LENGTH(out) && a < 65521 && b < 65521 && (∃ ys : \{bs}, ∃ zs : \{bs}, APPEND(ys,zs) == out && LENGTH(ys) == i && adler_chunk(ys,adler_lo(val(adler)),adler_hi(val(adler))) == (a,b)))",
  )
  def(
    "adler_deferred", "adler_deferred(adler,out,i,k,a,b) == (adler_at(adler,out,i,MOD(a,65521),MOD(b,65521)) && k <= 5552 && a <= 65520 + 255*k && b <= adler_bound(k) && a < 4294967296 && b < 4294967296)",
  )
  let _ = lemma(
    "adler_start",
    "∀ adler : Word[32], ∀ out : \{bs}, adler_at(adler,out,0,adler_lo(val(adler)),adler_hi(val(adler)))",
    seq([
      gen(),
      @tactics.mp_tac(at("adler_seed_bounds",["val((adler : Word[32]))"])),strip(),
      arw([thm("adler_at"), @arith.thm("LE_0")]),
      calc(),
      rw([]),
      exs(["(NIL : \{bs})", "(out : \{bs})"]),
      rw([@lists.thm("APPEND"), @lists.thm("LENGTH"), thm("adler_chunk")]),
    ]),
  )
  let _ = lemma(
    "adler_enter",
    "∀ adler : Word[32], ∀ out : \{bs}, ∀ i : Num, ∀ a : Num, ∀ b : Num, adler_at(adler,out,i,a,b) → adler_deferred(adler,out,i,0,a,b)",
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
    "∀ adler : Word[32], ∀ out : \{bs}, ∀ i : Num, ∀ a : Num, ∀ b : Num, ∀ k : Num, adler_deferred(adler,out,i,k,a,b) && k < 5552 && i < LENGTH(out) → adler_deferred(adler,out,i+1,k+1,a+val(EL(i,out)),b+(a+val(EL(i,out))))",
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
    "∀ adler : Word[32], ∀ out : \{bs}, ∀ i : Num, ∀ a : Num, ∀ b : Num, adler_at(adler,out,i,a,b) && LENGTH(out) <= i → i == LENGTH(out) && adler32_seed_update(val(adler),out) == 65536*b+a",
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
        thm("adler32_seed_update"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
    ]),
  )
}

///|
let adler_vars : String = "∀ adler : Word[32], ∀ src : Word[32], ∀ off : Word[32], ∀ dst : Word[32], ∀ out : List[Word[8]], ∀ upper : Num, ∀ zfact : Bool, ∀ fp : \{rty}, "

///|
pub let adler_mem : String = "star(pts(val((dst : Word[32])),(out : List[Word[8]])),\{frame})"

///|
pub let adler_limits : String = "(zfact : Bool) && LENGTH((out : List[Word[8]])) <= (upper : Num) && LENGTH((out : List[Word[8]])) < 2147483648 && val((dst : Word[32])) + LENGTH(out) <= 4294967296"

///|
let adler_update_pre : String = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == \{values(["adler", "src", "off", "word(LENGTH((out : List[Word[8]])))"])} && (word_add(src,off) == dst && \{adler_limits}) && \{adler_mem}(h)"

///|
let adler_update_post : String = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == \{values(["word(adler32_seed_update(val((adler : Word[32])),out))"])} && ((zfact : Bool)) && \{adler_mem}(h)"

///|
let adler_update_zeros : String = hol_list(
  Array::make(4, i32("word(0)")) + Array::make(8, v128(vec_zero)),
)

///|
let adler_temps : Array[String] = ["(tmp0 : V128)", "(tmp1 : V128)"]

///|
/// The optimizer uses locals 10 and 15 for the input vectors and reuses
/// local 10 for the weighted result. Neither temporary is live across rows.
fn adler_state(inner : Bool, rank : String, vector~ : Bool = false) -> String {
  let k = if inner { "k" } else { "0" }
  let count = if inner { "∃ k : Num, " } else { "" }
  let bind = if vector { accum_names.map(x => "∃ \{x} : V128, ").join("") } else { "" }
  let fact = if inner {
    let cursor = if vector { accum_pred } else { "adler_deferred(adler,out,i,k,a,b)" }
    "\{cursor} && LENGTH(out)-i+k == (outer : Num)"
  } else {
    "adler_at(adler,out,i,a,b)"
  }
  let regs = ["adler","dst","off","word(LENGTH(out))","word(i)","word(a)","word(\{k})","word(b)"]
  let acc = if vector { accum_names } else { Array::make(6,vec_zero) }
  let vec = [acc[0],acc[1],"tmp0"] + acc[2:].to_owned() + ["tmp1"]
  let lc = hol_list(regs.map(i32) + vec.map(v128))
  state_lambda +
  "vs == NIL && (∃ i : Num, ∃ a : Num, ∃ b : Num, \{count}∃ tmp0 : V128, ∃ tmp1 : V128, \{bind}\{adler_limits} && \{fact} && \{rank} && lc == \{lc} && \{adler_mem}(h))"
}

///|
fn vector_state(rank : String) -> String {
  adler_state(true,rank,vector=true)
}

///|
fn vector_facts() -> @tactics.Tactic raise {
  seq([
    @tactics.first_assum(t => {
      if @logic.head_name(@kernel.concl(t)) != "adler_simd" {
        return @tactics.no_tac
      }
      @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("adler_simd")]))(t))
    }),
    both([@equal.gsym(@words.thm("WORD_ADD"))]),
    adler_facts(),
  ])
}

///|
fn vector_vcs() -> Array[@tactics.Tactic] raise {
  let facts = vector_facts()
  let load = seq([facts,@int.asm_arith_tac])
  let x = "deserialise_v128(take(16,drop((i : Num),(out : \{bs}))))"
  let y = "deserialise_v128(take(16,drop((i : Num)+16,(out : \{bs}))))"
  let step = seq([
    facts,
    exs(["(i : Num)+32","(a : Num)","(b : Num)","(k : Num)+32",x,y]+advance_accum(x,y,typed=true)),
    val_words_tac(),
    rw([@arith.thm("ADD_CLAUSES")]),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(@list.List([
      solve(seq([@tactics.match_mp_tac(thm("adler_simd_step")),arw([]),@int.asm_arith_tac])),
      @int.asm_arith_tac,
    ])),
  ])
  let done = seq([
    facts,
    exs(["(i : Num)","(a : Num)","(b : Num)","(k : Num)"]+adler_temps+accum_names.map(typed_vec)),
    arw([]),@int.asm_arith_tac,
  ])
  [load,load,step,done]
}

///|
fn vector_rank(enter : Bool) -> @tactics.Tactic raise {
  let vals = ["(i : Num)","(a : Num)","(b : Num)",if enter { "0" } else { "(k : Num)" }] +
    adler_temps + (if enter { Array::make(6,vec_zero) } else { accum_names.map(typed_vec) })
  let rows = if enter { @tactics.all_tac } else {
    seq([
      @tactics.first_assum(t => {
        if @logic.head_name(@kernel.concl(t)) != "adler_simd" {
          return @tactics.no_tac
        }
        @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("adler_simd"),thm("adler_blocks")]))(t))
      }),
    ])
  }
  seq([
    strip(),arw([]),rows,
    exs([if enter { "173" } else { "173-(rows : Num)" }]),
    @tactics.thenl(@tactics.conj_tac,@list.List([
      @int.asm_arith_tac,
      seq([exs(vals),asimp([@arith.thm("ADD_CLAUSES"),thm("adler_simd_start")]),@int.asm_arith_tac]),
    ])),
  ])
}

///|
fn fold_vcs() -> Array[@tactics.Tactic] raise {
  let w = vec_weighted(col_names.map(typed_vec),adler_weights())
  let a = "(a : Num)+adler_hsum((sums : V128))"
  let b = "(b : Num)+(a : Num)*(k : Num)+adler_hsum((before : V128))*32+adler_hsum(\{w})"
  let folded = seq([
    exs(["(i : Num)",a,b,"(k : Num)",w,adler_temps[1]]),
    rw([@equal.gsym(@words.thm("WORD_ADD")),@equal.gsym(@words.thm("WORD_MUL")),
      @words.thm("word_jshl"),@words.thm("VAL_WORD"),@words.thm("DIMINDEX_32")]),
    calc(),
    rw([@words.thm("WORD_SHL_WORD")]),calc(),
    arw([@equal.gsym(@words.thm("WORD_ADD")),@equal.gsym(thm("adler_hsum")),
      arith("∀ n : Num, 32*n == n*32")]),
    @tactics.match_mp_tac(thm("adler_simd_fold")),arw([]),
  ])
  let empty = seq([
    vector_facts(),
    both([@equal.gsym(@words.thm("VAL_EQ"))]),val_words_tac(),
    @logic.subst_only("k"),
    both([]),@logic.split_conjs(),
    seq(accum_names.map(@logic.subst_only)),
    both([thm("adler_hzero"),thm("adler_dots_zero"),@arith.thm("MULT_CLAUSES"),@arith.thm("ADD_CLAUSES")]),
    exs(["(i : Num)","(a : Num)","(b : Num)","0"]+adler_temps),
    arw([@arith.thm("ADD_CLAUSES")]),val_words_tac(),
  ])
  [folded,empty]
}

///|
fn prove_update_loops() -> Fragment raise {
  let pre = body_pre("(\{adler_update_pre})", "args", adler_update_zeros)
  let post = body_post("(\{adler_update_post})")
  let code = @wasm.code_of_wat(adler_update_wat)
  let (init, outer, finish) = split_loop(code)
  let (_, vector, rest) = split_loop(outer)
  let (fold, inner, reduce) = split_loop(@lists.mk_list(@list.List(rest),@kernel.type_of(rest[0])))
  let ib = adler_state(true, "5552-k < r")
  let ob = adler_state(false, "LENGTH(out)-i < outer")
  let before = adler_state(true, "5552-k == r")
  let after = adler_state(true, "!(k < 5552 && i < LENGTH(out))")
  let vars = adler_vars + "∀ rp : \{sassn}, ∀ outer : Num, "
  let start = adler_state(false, "LENGTH(out)-i == (outer : Num)")
  let exit = vector_state("!(k < 5521 && i+31 < LENGTH(out))")
  let rows = fragment(
    "adler_vector_body",vars + "∀ r : Num, ","rp",vector_state("k+32*r == 5536"),
    @basics.dest_list(vector).to_array(),exit,
    "[\{vector_state("5536 < k+32*r")},\{ob},rp]",vector_vcs(),
  ).ranked("adler_vector_loop","r","173",start,vector_rank(false),vector_rank(true))
  let tail = adler_state(true,"true")
  let combine = fragment(
    "adler_fold",vars,"rp",exit,fold,tail,"[\{ob},rp]",fold_vcs(),
  )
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
  let bytes = body.ranked(
    "adler_byte_loop",
    "r",
    "5552",
    tail,
    adler_rank(true),
    adler_rank(true),
  )
  let complete = adler_state(false, "LENGTH(out) <= i")
  let rem = seq([val_words_tac(), @int.asm_arith_tac])
  let reduced_vc = seq([
    adler_facts(),
    exs(["(i : Num)", "MOD((a : Num),65521)", "MOD((b : Num),65521)"] + adler_temps),
    asimp([thm("adler_zmod")]),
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
  let chunks = rows.then_(combine).then_(bytes)
    .then_(reduced)
    .ranked(
      "adler_chunks",
      "outer",
      "(upper : Num)",
      first,
      adler_rank(false),
      adler_rank(false),
    )
  let start_vc = seq([
    exs(["0", "adler_lo(val((adler : Word[32])))", "adler_hi(val((adler : Word[32])))", vec_zero, vec_zero]),
    arw([thm("adler_start"),thm("adler_init_words"), @arith.thm("SUB_0")]),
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
    [rem,rem,start_vc],
  )
  let finish_vc = seq([
    @tactics.mp_tac(
      at("adler_end", ["(adler : Word[32])","(out : \{bs})", "(i : Num)", "(a : Num)", "(b : Num)"]),
    ),
    arw([]),
    strip(),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("adler_at")]))),
    @logic.split_conjs(),
    asimp([thm("adler_pack_words")]),
  ])
  let finish = fragment(
    "adler_result",
    adler_vars + "∀ rp : \{sassn}, ",
    "rp",
    complete,
    finish,
    post,
    "[rp]",
    [finish_vc],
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
      thm("adler_zand_bool"),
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
    exs(["(i : Num)+1", a, "(b : Num)+(\{a})", "(k : Num)+1"] + adler_temps),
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
    exs(["(i : Num)", "(a : Num)", "(b : Num)", "(k : Num)"] + adler_temps),
    arw([]),
  ])
  [seq([facts, @int.asm_arith_tac]), next, done]
}

///|
fn adler_rank(inner : Bool) -> @tactics.Tactic raise {
  let r = if inner {
    "5552-(k : Num)"
  } else {
    "LENGTH((out : \{bs}))-(i : Num)"
  }
  let vals = ["(i : Num)", "(a : Num)", "(b : Num)"]
  if inner {
    vals.push("(k : Num)")
  }
  seq([
    strip(),
    arw([]),
    @tactics.exists_tac(tm(r)),
    @tactics.conj_tac,
    @tactics.first(
      @list.List([
        solve(@int.asm_arith_tac),
        seq([
          exs(vals + adler_temps),
          arw([@arith.thm("ADD_CLAUSES")]),
          calc(),
          asimp([thm("adler_enter")]),
        ]),
      ]),
    ),
  ])
}

///|
let shared_update : Ref[Fragment?] = Ref::{ val: None }

///|
fn share_update(proof : Fragment) -> Unit raise {
  shared_update.val = Some(proof)
  @logic.record("adler_update_body", @bool.gen_all(proof.safe))
}

///|
/// Other closures can specialize this proof of the extracted SIMD Adler-32
/// instruction list to their own call environment and return assertion. The
/// consumer checks equality with its own extracted code in the HOL kernel.
pub fn update_proof() -> (String, String, @kernel.Thm, @kernel.Thm) raise {
  load()
  let proof = shared_update.val.unwrap()
  (adler_update_pre, adler_update_post, proof.safe, proof.term)
}

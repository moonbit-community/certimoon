// Binary verification of the compiled MoonBit `crc32` function.
//
// Everything here is test-only (`*_test.mbt` and `for "test"` imports):
// `moon build binverify/crc32_bitwise --target wasm --release` never compiles HOL Light or
// CertiMoon. The Wasm code comes from `crc32_code_test.mbt`, extracted from
// `_build/wasm/release/.../binverify/crc32_bitwise/crc32_bitwise.wasm` by tools/extract_wasm_export.py,
// and is read into HOL terms with `@wasm.code_of_wat`.
//
// The specification is package crc32's bitwise CRC-32 (`crc32(bs)`, from
// `crc_bit`, `crc_bits`, `crc_byte` and `crc_upd`): the compiled MoonBit
// function computes the same checksum as package crc32's hand-written
// slicing-by-4 code.
//
// MoonBit's `for i = 0, c = ...; ...; { continue i + 1, c1 }` loops compile
// to loops with parameters (`loop (type 2) (param i32 i32) (result i32)`):
// the loop state is passed on the stack, and the invariants below describe
// it (`vs == [i, c]`) as well as the locals (logic/loop_params.mbt).

///|
using @logic {
  body_post,
  body_pre,
  call_post,
  call_pre,
  def,
  fprop,
  have,
  heap,
  lemma,
  program,
  record,
  rty,
  sassn,
  section,
  seq,
  solve,
  subst_vars,
  sym_prove,
  thm,
  ths,
  tm,
  w32,
  w8,
}

///|
let crc32bin_theory_ref : Ref[@logic.Extension?] = Ref::{ val: None }

///|
fn crc32bin_extension() -> @logic.Extension raise {
  match crc32bin_theory_ref.val {
    Some(ext) => ext
    None => {
      @crc32.load()
      let ext = @logic.extend_theory(
        "crc32_bitwise",
        fn() raise { build_crc32bin_theory() },
        title="Compiled MoonBit Bitwise CRC-32",
      )
      crc32bin_theory_ref.val = Some(ext)
      ext
    }
  }
}

///|
/// A tactic proving a word identity by bit-blasting.
fn crcbin_blast_tac() -> @tactics.Tactic {
  g => @tactics.accept_tac(@words.word_blast(g.1))(g)
}

///|
/// Signed comparisons on [0, 2^31), and the bitwise steps the compiled
/// loops take, in terms of package crc32's specification.
fn prove_crc32bin_facts() -> Unit raise {
  let w = w32
  let lb = "List[\{w8}]"
  let val_word = [@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]
  let ival_nonneg = (x : String) => have(
    "ival((\{x} : \{w})) == int_of_num(val(\{x}))",
    seq([
      @tactics.match_mp_tac(thm("crcbin_ival_nonneg")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "crcbin_ival_nonneg",
    "∀ x : \{w}, val(x) < 2147483648 → ival(x) == int_of_num(val(x))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@words.thm("ival"), @words.thm("DIMINDEX_32")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(ths([@int.thm("INT_OF_NUM_LT")])),
      have("!(2147483648 <= val((x : \{w})))", @int.asm_arith_tac),
      have("val((x : \{w})) < 2147483648", @int.asm_arith_tac),
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
  let rel = (name : String, op : String, num_op : String, ints : Array[String]) => lemma(
    name,
    "∀ x : \{w}, ∀ y : \{w}, val(x) < 2147483648 && val(y) < 2147483648 → (\{op}(x, y) == \{num_op})",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@words.thm(op), @words.thm("irelational2")])),
      ival_nonneg("x"),
      ival_nonneg("y"),
      @simp.asm_rewrite_tac(ths(ints.map(@int.thm))),
      @tactics.try_tac(@int.arith_tac),
    ]),
  )
  let _ = rel("crcbin_ilt", "word_ilt", "(val(x) < val(y))", ["INT_OF_NUM_LT"])
  let _ = rel("crcbin_ile", "word_ile", "(val(x) <= val(y))", ["INT_OF_NUM_LE"])
  let _ = rel("crcbin_ige", "word_ige", "(val(y) <= val(x))", [
    "INT_OF_NUM_GE", "INT_OF_NUM_LE",
  ])
  // the low bit, as `c & 1 != 0` tests it
  let _ = lemma(
    "crcbin_bit0",
    "∀ d : \{w}, (word_and(d, word(1)) == word(0)) == !bit(0, d)",
    seq([
      @tactics.gen_tac,
      @simp.rewrite_tac(
        ths([
          @words.thm("WORD_EQ_BITS_ALT"),
          @words.thm("BIT_WORD_AND"),
          @words.thm("BIT_WORD_0"),
          @words.thm("BIT_WORD_1"),
          @words.thm("DIMINDEX_32"),
        ]),
      ),
      @meson.meson_tac(ths([@int.arith_rule(tm("0 < 32"))])),
    ]),
  )
  let _ = lemma(
    "crcbin_jushr1",
    "∀ d : \{w}, word_jushr(d, word(1)) == word_ushr(d, 1)",
    seq([
      @tactics.gen_tac,
      @simp.rewrite_tac(ths([@words.thm("word_jushr")] + val_word)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
    ]),
  )
  // one step of the inner loop: either branch of its `if` is crc_bit
  let step_rws = ths([
    @crc32.thm("crc_bit"),
    thm("crcbin_bit0"),
    thm("crcbin_jushr1"),
  ])
  let _ = lemma(
    "crcbin_bit_odd",
    "∀ d : \{w}, !(word_and(d, word(1)) == word(0)) → word_xor(word_jushr(d, word(1)), word(3988292384)) == crc_bit(d)",
    seq([
      @tactics.gen_tac,
      @simp.rewrite_tac(step_rws),
      @tactics.disch_tac,
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "crcbin_bit_even",
    "∀ d : \{w}, word_and(d, word(1)) == word(0) → word_jushr(d, word(1)) == crc_bit(d)",
    seq([
      @tactics.gen_tac,
      @simp.rewrite_tac(step_rws),
      @tactics.disch_tac,
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "crcbin_bits_suc",
    "∀ n : Num, ∀ x : \{w}, crc_bits(n + 1, x) == crc_bit(crc_bits(n, x))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([@crc32.thm("crc_bits_add")])),
      @tactics.subst1_tac(@int.arith_rule(tm("1 == SUC(0)"))),
      @simp.rewrite_tac(ths([@crc32.thm("crc_bits")])),
    ]),
  )
  let _ = lemma(
    "crcbin_ones",
    "word_not((word(0) : \{w})) == word(4294967295)",
    crcbin_blast_tac(),
  )
  let _ = lemma(
    "crcbin_upd_snoc",
    "∀ c : \{w}, ∀ ys : \{lb}, ∀ b : \{w8}, crc_upd(c, APPEND(ys, [b])) == crc_byte(crc_upd(c, ys), b)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(
        ths([@crc32.thm("crc_upd_append"), @crc32.thm("crc_upd")]),
      ),
    ]),
  )
  // the bytes read so far, one more
  let _ = lemma(
    "crcbin_split_next",
    "∀ bs : \{lb}, ∀ ys : \{lb}, ∀ zs : \{lb}, APPEND(ys, zs) == bs && LENGTH(ys) < LENGTH(bs) → APPEND(APPEND(ys, [EL(LENGTH(ys), bs)]), TL(zs)) == bs",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.struct_cases_tac(
        @bool.ispec(tm("(zs : \{lb})"), @lists.thm("list_CASES")),
      ),
      @simp.rewrite_tac(
        ths([
          @lists.thm("APPEND_NIL"),
          @lists.thm("LENGTH_APPEND"),
          @lists.thm("LENGTH"),
          @lists.thm("TL"),
        ]),
      ),
      @tactics.repeat_tac(@tactics.strip_tac),
      subst_vars(),
      @tactics.try_tac(solve(@int.asm_arith_tac)),
      @simp.rewrite_tac(
        ths([
          @lists.thm("EL_APPEND"),
          @int.arith_rule(tm("∀ n : Num, !(n < n)")),
          @arith.thm("SUB_REFL"),
          @lists.thm("EL"),
          @lists.thm("HD"),
          @equal.gsym(@lists.thm("APPEND_ASSOC")),
          @lists.thm("APPEND"),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "crcbin_val_lt",
    "∀ n : Num, n < 4294967296 → val((word(n) : \{w})) == n",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths(val_word)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.match_mp_tac(@arith.thm("MOD_LT")),
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
}

///|
/// The precondition of a load rule, with a frame, as the core's entailments
/// take it apart: the stack and locals equal v and l, the heap split.
fn crcbin_region_ent(at : @kernel.Thm) -> @tactics.Tactic raise {
  let rws = [
    thm("st"),
    thm("star_pure_r"),
    @class.thm("ETA_AX"),
    thm("pts_split"),
    @lists.thm("LENGTH_APPEND"),
    @lists.thm("LENGTH"),
    @lists.thm("APPEND"),
    @arith.thm("ADD_0"),
    thm("star_assoc"),
    thm("star_comm"),
    thm("star_left_comm"),
    at,
  ]
  seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @simp.rewrite_tac(
      ths([thm("st"), thm("star_pure_r"), @class.thm("ETA_AX")]),
    ),
    @tactics.repeat_tac(@tactics.strip_tac),
    subst_vars(),
    @tactics.try_tac(@tactics.exists_tac(tm("(v : List[Value])"))),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths(rws))),
    @tactics.rule_assum_tac(th => @equal.conv_rule(@calc_num.num_reduce_conv, th)),
    @simp.rewrite_tac(ths(rws)),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @simp.asm_rewrite_tac(ths(rws)),
  ])
}

///|
/// i32.load8_u from a MoonBit Bytes: `p + i` reads byte i (zero-extended).
fn prove_crc32bin_byte_load() -> Unit raise {
  let w = w32
  let lb = "List[\{w8}]"
  let i = (x : String) => "V_num(ConstInt32(\{x}))"
  let region = (bs : String) => "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => star(pts(val(P), \{bs}), fp(gs, ms), h)"
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ P : \{w}, ∀ fp : \{rty}, ∀ J : \{w}, ∀ al : Num, ∀ ys : \{lb}, ∀ zs : \{lb}"
  let at = "val(word_add((P : \{w}), (J : \{w}))) == val(P) + LENGTH((ys : \{lb}))"
  let frame = "(vs0 : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs0 == (v : List[Value]) && ls == (l : List[Value]) && star(pts(val((P : \{w})), (ys : \{lb})), star(pts(val(P) + LENGTH(ys) + 1, (zs : \{lb})), (fp : \{rty})(gs, ms)), h)"
  let one = "APPEND(ys, APPEND([b], zs))"
  let base = @bool.ispecl(
    @list.List(
      [
        frame, "word_add((P : \{w}), (J : \{w}))", "(al : Num)", "0", "Tp_i8", "U",
        "[(b : \{w8})]",
      ].map(tm),
    ),
    thm("sl_load_packed_i32"),
  )
  let (_, triple) = @basics.dest_imp(@kernel.concl(base))
  guard @basics.strip_comb(triple).1.to_array() is [bp, _, bq] else {
    raise Failure("crcbin byte load")
  }
  let _ = lemma(
    "st_crcbin_byte_load_split",
    "\{vars}, ∀ b : \{w8}, \{at} → sl_triple(st(APPEND(v, [\{i("word_add(P, J)")}]), l, \{region(one)}), [Load(T_i32, SOME((Tp_i8, U)), al, 0)], st(APPEND(v, [\{i("deserialise_i32(sign_extend(U, 4, [b]))")}]), l, \{region(one)}))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.match_mp_tac(thm("sl_conseq")),
      @tactics.exists_tac(bp),
      @tactics.exists_tac(bq),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(
            seq([
              @tactics.match_mp_tac(base),
              @simp.rewrite_tac(
                ths([@lists.thm("LENGTH"), @wasm.thm("tp_num_length")]),
              ),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
            ]),
          ),
          solve(crcbin_region_ent(@kernel.assume_rule(tm(at)))),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "st_crcbin_byte_load",
    "∀ v : List[Value], ∀ l : List[Value], ∀ P : \{w}, ∀ bs : \{lb}, ∀ fp : \{rty}, ∀ J : \{w}, ∀ al : Num, val(P) + LENGTH(bs) <= 4294967296 && val(J) < LENGTH(bs) → sl_triple(st(APPEND(v, [\{i("word_add(P, J)")}]), l, \{region("bs")}), [Load(T_i32, SOME((Tp_i8, U)), al, 0)], st(APPEND(v, [\{i("word_zx(EL(val(J), bs))")}]), l, \{region("bs")}))",
    seq([
      @simp.rewrite_tac(ths([@equal.gsym(thm("deserialise_byte"))])),
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([tm("(bs : \{lb})"), tm("val((J : \{w}))")]),
          thm("split1"),
        ),
      ),
      @simp.asm_rewrite_tac(ths([])),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @logic.use_eqs(t => @logic.eq_of(t, "EL")),
      @logic.subst_only("bs"),
      @tactics.match_mp_tac(thm("st_crcbin_byte_load_split")),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(
          ths([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH")]),
        ),
      ),
      @tactics.first_assum(th => if @logic.eq_of(@kernel.concl(th), "LENGTH") {
        @simp.rewrite_tac(ths([th]))
      } else {
        @tactics.no_tac
      }),
      @tactics.match_mp_tac(thm("data_addr")),
      @tactics.exists_tac(tm("LENGTH((ys : \{lb})) + 1")),
      @int.asm_arith_tac,
    ]),
  )
}

///|
/// Build a list of `n` locals where `bound` maps selected slot indices to
/// expressions and every other slot is `s(k)`, for one scratch map
/// `s : (Num) -> Value` (the compiler's temporaries the proof ignores).
fn crcbin_locals(n : Int, bound : Map[Int, String], scratch~ : String = "s") -> String {
  let slots = []
  for k in 0..<n {
    match bound.get(k) {
      Some(expr) => slots.push(expr)
      None => slots.push("\{scratch}(\{k})")
    }
  }
  "[" + slots.join(", ") + "]"
}

///|
/// A `(k : Num) -> Value` whose values at `start..` are `vals`.
fn crcbin_scratch_fn(start : Int, vals : Array[String]) -> String {
  let mut body = vals[vals.length() - 1]
  for idx = vals.length() - 2; idx >= 0; idx = idx - 1 {
    body = "if k == \{start + idx} { \{vals[idx]} } else { \{body} }"
  }
  "(k : Num) => \{body}"
}

///|
fn prove_crc32bin_module() -> Unit raise {
  let w = w32
  let lb = "List[\{w8}]"
  let i = (x : String) => "V_num(ConstInt32(\{x}))"
  let z = i("word(0)")
  let len_code = program(
    "crcbin_array_length_code",
    @term_syntax.print_term(@wasm.code_of_wat(crc32bin_func_0_wat)),
  )
  let range_code = program(
    "crcbin_check_range_code",
    @term_syntax.print_term(@wasm.code_of_wat(crc32bin_func_1_wat)),
  )
  let crc_code = program(
    "crcbin_code",
    @term_syntax.print_term(@wasm.code_of_wat(crc32bin_func_2_wat)),
  )
  // the three functions' specs
  let p_len = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == [\{i("(p : \{w})")}] && star(pts(val(word_sub(p, word(4))), serialise_i32((n : \{w}))), (R : \{rty})(gs, ms), h)"
  let q_len = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => res == [\{i("(n : \{w})")}] && star(pts(val(word_sub((p : \{w}), word(4))), serialise_i32(n)), (R : \{rty})(gs, ms), h)"
  let p_range = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == [\{i("(idx : \{w})")}, \{i("(lo : \{w})")}, \{i("(hi : \{w})")}] && word_ige(idx, lo) && word_ile(idx, hi) && (R : \{rty})(gs, ms, h)"
  let q_range = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => res == NIL && (R : \{rty})(gs, ms, h)"
  // a MoonBit Bytes at p: its length at p - 4, its bytes from p
  let mem = (p : String, bs : String, fp : String, h : String) => "star(pts(val(\{p}), \{bs}), star(pts(val(word_sub(\{p}, word(4))), serialise_i32(word(LENGTH(\{bs})))), \{fp}(gs, ms)), \{h})"
  let m = (h : String) => mem("(p : \{w})", "(bs : \{lb})", "(fp : \{rty})", h)
  let region = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => \{m("h")}"
  let p_crc = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == [\{i("(p : \{w})")}] && val(p) + LENGTH((bs : \{lb})) <= 4294967296 && LENGTH(bs) < 2147483648 && \{m("h")}"
  let q_crc = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => res == [\{i("crc32((bs : \{lb}))")}] && \{m("h")}"
  def(
    "crcbin_spec",
    "crcbin_spec((inst : Inst), (a : Num), (P : \{fprop}), (Q : \{fprop})) == (" +
    "(a == sfunc_ind(inst, 0) && (∃ p : \{w}, ∃ n : \{w}, ∃ R : \{rty}, P == (\{p_len}) && Q == (\{q_len}))) || " +
    "(a == sfunc_ind(inst, 1) && (∃ idx : \{w}, ∃ lo : \{w}, ∃ hi : \{w}, ∃ R : \{rty}, P == (\{p_range}) && Q == (\{q_range}))) || " +
    "(a == sfunc_ind(inst, 2) && (∃ p : \{w}, ∃ bs : \{lb}, ∃ fp : \{rty}, P == (\{p_crc}) && Q == (\{q_crc}))))",
  )
  let spec_case = (name : String, idx : Int, vars : Array[String], p : String, q : String, disj : Array[@tactics.Tactic]) => lemma(
    name,
    "∀ inst : Inst, " +
    vars.map(v => "∀ \{v}, ").join("") +
    "crcbin_spec(inst, sfunc_ind(inst, \{idx}), \{p}, \{q})",
    seq(
      [
        @tactics.repeat_tac(@tactics.gen_tac),
        @simp.rewrite_tac(ths([thm("crcbin_spec")])),
      ] +
      disj +
      vars.map(v => @tactics.exists_tac(tm("(" + v + ")"))) +
      [@simp.rewrite_tac(ths([]))],
    ),
  )
  let len_call = spec_case(
    "crcbin_len_call",
    0,
    ["p : \{w}", "n : \{w}", "R : \{rty}"],
    p_len,
    q_len,
    [@tactics.disj1_tac],
  )
  let range_call = spec_case(
    "crcbin_range_call",
    1,
    ["idx : \{w}", "lo : \{w}", "hi : \{w}", "R : \{rty}"],
    p_range,
    q_range,
    [@tactics.disj2_tac, @tactics.disj1_tac],
  )
  let crc_call = spec_case(
    "crcbin_crc_call",
    2,
    ["p : \{w}", "bs : \{lb}", "fp : \{rty}"],
    p_crc,
    q_crc,
    [@tactics.disj2_tac, @tactics.disj2_tac],
  )
  // 0: array_length(p) reads the length at p - 4
  let pb0 = body_pre("(\{p_len})", "args", "NIL")
  let qb0 = body_post("(\{q_len})")
  let len_body = sym_prove(
    "crcbin_array_length_body",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, ∀ p : \{w}, ∀ n : \{w}, ∀ R : \{rty}, ∀ args : List[Value], sl_triple_g(crcbin_spec(inst), fs, tabs, inst, \{qb0}, \{pb0}, \{len_code}, \{qb0}, [\{qb0}])",
    [],
    [],
    rules=["st_const", "st_binop", "st_local_get", "st_cell_load"],
    kind="lemma",
  )
  // 1: check_range(idx, lo, hi) does not trap when lo <= idx <= hi
  let pb1 = body_pre("(\{p_range})", "args", "NIL")
  let qb1 = body_post("(\{q_range})")
  let range_body = sym_prove(
    "crcbin_check_range_body",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, ∀ idx : \{w}, ∀ lo : \{w}, ∀ hi : \{w}, ∀ R : \{rty}, ∀ args : List[Value], sl_triple_g(crcbin_spec(inst), fs, tabs, inst, \{qb1}, \{pb1}, \{range_code}, \{qb1}, [\{qb1}])",
    [],
    [],
    rules=["st_local_get", "st_relop"],
    kind="lemma",
  )
  // 2: crc32(p), two loops with parameters
  let zeros17 = "[" + Array::make(17, z).join(", ") + "]"
  let pb2 = body_pre("(\{p_crc})", "args", zeros17)
  let qb2 = body_post("(\{q_crc})")
  let i32 = "T_num(T_i32)"
  let loop_ty = "EL(2, inst_types(inst)) == Tf([\{i32}, \{i32}], [\{i32}])"
  let iw = "(word(LENGTH((ys : \{lb}))) : \{w})"
  let c0 = "crc_upd((word(4294967295) : \{w}), (ys : \{lb}))"
  let nw = "(word(LENGTH((bs : \{lb}))) : \{w})"
  let bb = "EL(val(\{iw}), (bs : \{lb}))"
  let bw = "(word_zx(\{bb}) : \{w})"
  let cb = "word_xor(\{c0}, \{bw})"
  // the outer loop: i bytes read (ys), c their CRC register; every local
  // but p is the compiler's. Write `APPEND(ys, zs) == bs` so `subst_facts_tac`
  // keeps `bs` as a variable rather than substituting it out.
  let outer = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "∃ ys : \{lb}, ∃ zs : \{lb}, ∃ s : (Num) -> Value, " +
    "vs == [\{i("(word(LENGTH(ys)) : \{w})")}, \{i("crc_upd((word(4294967295) : \{w}), ys)")}] && " +
    "lc == \{crcbin_locals(18, { 0: i("(p : \{w})") })} && " +
    "APPEND(ys, zs) == (bs : \{lb}) && \{m("h")}"
  // the inner loop's locals: what the outer body set, and six it sets
  let inner_locals = (x4 : String, x5 : String, x9 : String, x10 : String, x11 : String, x12 : String) => crcbin_locals(18, {
    0: i("(p : \{w})"),
    1: i(iw),
    2: i(c0),
    4: x4,
    5: x5,
    6: i(bw),
    7: i(nw),
    9: x9,
    10: x10,
    11: x11,
    12: x12,
    13: i(cb),
    14: i(bw),
    15: i(bw),
    16: i("(p : \{w})"),
    17: i(iw),
  })
  let xs6 = "∃ x4 : Value, ∃ x5 : Value, ∃ x9 : Value, ∃ x10 : Value, ∃ x11 : Value, ∃ x12 : Value, "
  // the inner loop: k bit steps on the register xored with the byte.
  // Write `crc_bits(...) == d` so `subst_facts_tac` keeps `d` as a variable.
  let inner = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "∃ k : \{w}, ∃ d : \{w}, \{xs6}" +
    "vs == [\{i("k")}, \{i("d")}] && " +
    "lc == \{inner_locals("x4", "x5", "x9", "x10", "x11", "x12")} && " +
    "val(k) <= 8 && crc_bits(val(k), \{cb}) == d && \{m("h")}"
  // after the inner loop: the byte's CRC step on top
  let after_inner = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "\{xs6}" +
    "vs == [\{i("crc_byte(\{c0}, \{bb})")}] && " +
    "lc == \{inner_locals("x4", "x5", "x9", "x10", "x11", "x12")} && \{m("h")}"
  // after the `if` on the low bit: crc_bit(d) on top
  let after_bit = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "∃ y12 : Value, " +
    "vs == [\{i("crc_bit((d : \{w}))")}] && " +
    "lc == \{inner_locals(i("(k : \{w})"), i("(d : \{w})"), i("word_add((k : \{w}), word(1))"), "(x10 : Value)", i("word_and((d : \{w}), word(1))"), "y12")} && \{m("h")}"
  let r_pts_fp = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => star(pts(val((p : \{w})), (bs : \{lb})), (fp : \{rty})(gs, ms), h)"

  let star_rearrange = seq([
    @tactics.repeat_tac(@tactics.strip_tac),
    @simp.once_rewrite_tac(ths([thm("star_left_comm")])),
    @simp.asm_rewrite_tac(ths([])),
  ])
  let len_split = have(
    "LENGTH((ys : \{lb})) + LENGTH((zs : \{lb})) == LENGTH((bs : \{lb}))",
    seq([
      @tactics.first_assum(th =>
        if @basics.aconv(@kernel.concl(th), tm("APPEND((ys : \{lb}), (zs : \{lb})) == (bs : \{lb})")) {
          @tactics.mp_tac(@equal.ap_term(tm("(LENGTH : (\{lb}) -> Num)"), th))
        } else {
          @tactics.no_tac
        }
      ),
      @simp.rewrite_tac(ths([@lists.thm("LENGTH_APPEND")])),
    ]),
  )
  let val_ys_bs = seq([
    len_split,
    have(
      "val((\{iw} : \{w})) == LENGTH((ys : \{lb}))",
      seq([@tactics.match_mp_tac(thm("crcbin_val_lt")), @int.asm_arith_tac]),
    ),
    have(
      "val((\{nw} : \{w})) == LENGTH((bs : \{lb}))",
      seq([@tactics.match_mp_tac(thm("crcbin_val_lt")), @int.asm_arith_tac]),
    ),
  ])
  let ys_lt_bs = seq([
    val_ys_bs,
    have(
      "LENGTH((ys : \{lb})) < LENGTH((bs : \{lb}))",
      seq([
        @tactics.mp_tac(@bool.ispecl(@list.List([tm(iw), tm(nw)]), thm("crcbin_ilt"))),
        @simp.asm_rewrite_tac(ths([])),
        @int.asm_arith_tac,
      ]),
    ),
  ])
  let val_8 = have(
    "val((word(8) : \{w})) == 8",
    seq([@tactics.match_mp_tac(thm("crcbin_val_lt")), @int.arith_tac]),
  )
  let bb_num = "EL(LENGTH((ys : \{lb})), (bs : \{lb}))"
  let bw_num = "(word_zx(\{bb_num}) : \{w})"
  let cb_num = "word_xor(\{c0}, \{bw_num})"

  let crc_body = sym_prove(
    "crcbin_body",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, ∀ p : \{w}, ∀ bs : \{lb}, ∀ fp : \{rty}, ∀ args : List[Value], \{loop_ty} → sl_triple_g(crcbin_spec(inst), fs, tabs, inst, \{qb2}, \{pb2}, \{crc_code}, \{qb2}, [\{qb2}])",
    [outer, inner],
    [
      // VC 1: outer loop entry (ys = NIL, zs = bs, all 17 scratch locals = 0)
      seq([
        @tactics.exists_tac(tm("(NIL : \{lb})")),
        @tactics.exists_tac(tm("(bs : \{lb})")),
        @tactics.exists_tac(tm("(k : Num) => \{z}")),
        @tactics.conv_tac(@equal.top_depth_conv(@equal.beta_conv)),
        @simp.rewrite_tac(
          ths([@lists.thm("LENGTH"), @lists.thm("APPEND"), @crc32.thm("crc_upd")]),
        ),
      ]),
      // VC 2: first `call 0` (array_length(p)) heap rearrangement
      star_rearrange,
      // VC 3: in-loop `call 1` (check_range(i, 0, len - 1)) precondition
      seq([
        ys_lt_bs,
        have(
          "val(word_sub((\{nw} : \{w}), word(1))) == LENGTH((bs : \{lb})) - 1",
          seq([
            @simp.rewrite_tac(ths([@words.thm("VAL_WORD_SUB_CASES"), @words.thm("VAL_WORD_1")])),
            @simp.asm_rewrite_tac(ths([])),
            have("1 <= LENGTH((bs : \{lb}))", @int.asm_arith_tac),
            @simp.asm_rewrite_tac(ths([])),
          ]),
        ),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            seq([
              have(
                "word_ige((\{iw} : \{w}), word(0)) == (val((word(0) : \{w})) <= val((\{iw} : \{w})))",
                seq([
                  @tactics.match_mp_tac(thm("crcbin_ige")),
                  @simp.rewrite_tac(ths([@words.thm("VAL_WORD_0")])),
                  @int.asm_arith_tac,
                ]),
              ),
              @simp.asm_rewrite_tac(ths([@words.thm("VAL_WORD_0")])),
              @int.asm_arith_tac,
            ]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                seq([
                  have(
                    "word_ile((\{iw} : \{w}), word_sub((\{nw} : \{w}), word(1))) == (val((\{iw} : \{w})) <= val(word_sub((\{nw} : \{w}), word(1))))",
                    seq([@tactics.match_mp_tac(thm("crcbin_ile")), @int.asm_arith_tac]),
                  ),
                  @simp.asm_rewrite_tac(ths([])),
                  @int.asm_arith_tac,
                ]),
                star_rearrange,
              ]),
            ),
          ]),
        ),
      ]),
      // VC 4: in-loop `i32.load8_u` bounds side condition
      seq([ys_lt_bs, @int.asm_arith_tac]),
      // VC 5: inner loop entry (k = 0, d = c ^ data[i])
      seq([
        @simp.rewrite_tac(ths([@words.thm("VAL_WORD_0"), @crc32.thm("crc_bits")])),
        @int.arith_tac,
      ]),
      // VC 6: inner `if` odd branch (`(d & 1) != 0`)
      seq([
        @tactics.match_mp_tac(thm("crcbin_bit_odd")),
        @simp.asm_rewrite_tac(ths([])),
      ]),
      // VC 7: inner `if` even branch (`(d & 1) == 0`)
      seq([
        @tactics.match_mp_tac(thm("crcbin_bit_even")),
        @simp.asm_rewrite_tac(ths([])),
      ]),
      // VC 8: inner `br 1` back-edge (k + 1, crc_bit(d))
      seq([
        val_8,
        have(
          "val((k : \{w})) < 8",
          seq([
            @tactics.mp_tac(@bool.ispecl(@list.List([tm("(k : \{w})"), tm("(word(8) : \{w})")]), thm("crcbin_ilt"))),
            @simp.asm_rewrite_tac(ths([])),
            @int.asm_arith_tac,
          ]),
        ),
        have(
          "val(word_add((k : \{w}), word(1))) == val(k) + 1",
          seq([
            @simp.rewrite_tac(ths([@words.thm("VAL_WORD_ADD"), @words.thm("VAL_WORD_1"), @words.thm("DIMINDEX_32")])),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @int.asm_arith_tac,
          ]),
        ),
        @simp.asm_rewrite_tac(ths([thm("crcbin_bits_suc")])),
        @int.asm_arith_tac,
      ]),
      // VC 9: inner loop exit (`!(k <_s 8)`) -> `crc_byte`
      seq([
        val_8,
        have(
          "val((k : \{w})) == 8",
          seq([
            @tactics.mp_tac(@bool.ispecl(@list.List([tm("(k : \{w})"), tm("(word(8) : \{w})")]), thm("crcbin_ilt"))),
            @simp.asm_rewrite_tac(ths([])),
            @int.asm_arith_tac,
          ]),
        ),
        @simp.rewrite_tac(ths([@crc32.thm("crc_byte")])),
        @tactics.pop_assum(th => @simp.asm_rewrite_tac(ths([@equal.gsym(th)]))),
      ]),
      // VC 10: outer `br 1` back-edge (ys' = ys ++ [bs[i]], zs' = TL(zs))
      seq([
        ys_lt_bs,
        @simp.asm_rewrite_tac(ths([])),
        @tactics.exists_tac(tm("APPEND((ys : \{lb}), [\{bb_num}])")),
        @tactics.exists_tac(tm("TL((zs : \{lb}))")),
        @tactics.exists_tac(
          tm(
            crcbin_scratch_fn(1, [
              i(iw),
              i(c0),
              i("crc_byte(\{c0}, \{bb_num})"),
              "(x4 : Value)",
              "(x5 : Value)",
              i(bw_num),
              i(nw),
              i("word_add(\{iw}, word(1))"),
              "(x9 : Value)",
              "(x10 : Value)",
              "(x11 : Value)",
              "(x12 : Value)",
              i(cb_num),
              i(bw_num),
              i(bw_num),
              i("(p : \{w})"),
              i(iw),
            ]),
          ),
        ),
        @tactics.conv_tac(@equal.top_depth_conv(@equal.beta_conv)),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @simp.rewrite_tac(
          ths([
            @lists.thm("LENGTH_APPEND"),
            @lists.thm("LENGTH"),
            @int.arith_rule(tm("SUC(0) == 1")),
            @words.thm("WORD_ADD"),
            thm("crcbin_upd_snoc"),
          ]),
        ),
        @tactics.match_mp_tac(thm("crcbin_split_next")),
        @simp.asm_rewrite_tac(ths([])),
      ]),
      // VC 11: outer loop exit (`!(i <_s len)`) -> `c ^ 0xFFFFFFFF == crc32(bs)`
      seq([
        val_ys_bs,
        have(
          "LENGTH((ys : \{lb})) == LENGTH((bs : \{lb}))",
          seq([
            @tactics.mp_tac(@bool.ispecl(@list.List([tm(iw), tm(nw)]), thm("crcbin_ilt"))),
            @simp.asm_rewrite_tac(ths([])),
            @int.asm_arith_tac,
          ]),
        ),
        have(
          "(zs : \{lb}) == NIL",
          seq([
            @simp.rewrite_tac(ths([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))])),
            @int.asm_arith_tac,
          ]),
        ),
        have(
          "(ys : \{lb}) == (bs : \{lb})",
          @meson.asm_meson_tac(ths([@lists.thm("APPEND_NIL")])),
        ),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @simp.asm_rewrite_tac(
              ths([@crc32.thm("crc32"), @crc32.thm("xor_ones"), thm("crcbin_ones")]),
            ),
            star_rearrange,
          ]),
        ),
      ]),
    ],
    afters=[after_inner, after_bit],
    specs=[len_call, range_call],
    calls=[
      (0, ["(inst : Inst)", "(p : \{w})", nw, r_pts_fp]),
      (0, ["(inst : Inst)", "(p : \{w})", nw, r_pts_fp]),
      (1, ["(inst : Inst)", iw, "(word(0) : \{w})", "word_sub(\{nw}, word(1))", region]),
    ],
    rules=[
      "st_const", "st_binop", "st_relop", "st_local_get", "st_local_set", "st_local_tee",
      "st_crcbin_byte_load",
    ],
    kind="lemma",
  )

  // 4. Combine all 3 verified function bodies via sl_funs_g
  let tf0 = "Tf([\{i32}], [\{i32}])"
  let tf1 = "Tf([\{i32}, \{i32}, \{i32}], (NIL : List[Valtype]))"
  let tf2 = "Tf([\{i32}], [\{i32}])"
  let locals17_tys = "[" + Array::make(17, i32).join(", ") + "]"
  let natives =
    "EL(sfunc_ind(inst, 0), fs) == Func_native(inst, \{tf0}, (NIL : List[Valtype]), \{len_code}) && " +
    "EL(sfunc_ind(inst, 1), fs) == Func_native(inst, \{tf1}, (NIL : List[Valtype]), \{range_code}) && " +
    "EL(sfunc_ind(inst, 2), fs) == Func_native(inst, \{tf2}, \{locals17_tys}, \{crc_code})"

  let zeros_rws = [
    @wasm.thm("n_zeros"),
    @lists.thm("MAP"),
    @wasm.thm("bitzero"),
    @wasm.thm("bitzero_num"),
    @wasm.thm("those"),
    @wasm.thm("map_option"),
  ]
  let witnesses = (t1 : String, t2 : String, ts : String, code : String, zs : String) =>
    seq([t1, t2, ts, code, zs].map(t => @tactics.exists_tac(tm(t))))
  let parts = (body : @kernel.Thm, vars : Array[String], has_ty : Bool) =>
    seq([
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(@tactics.first_assum(th => @tactics.accept_tac(th))),
          solve(
            seq([
              @tactics.x_gen_tac(tm("(args : List[Value])")),
              if has_ty {
                seq([
                  @tactics.match_mp_tac(
                    @bool.ispecl(
                      @list.List(
                        (["(fs : List[Cl])", "(tabs : List[(Tab_t, List[V_ref])])", "(inst : Inst)"] + vars + ["(args : List[Value])"]).map(tm),
                      ),
                      body,
                    ),
                  ),
                  @tactics.first_assum(th => @tactics.accept_tac(th)),
                ])
              } else {
                @tactics.accept_tac(
                  @bool.ispecl(
                    @list.List(
                      (["(fs : List[Cl])", "(tabs : List[(Tab_t, List[V_ref])])", "(inst : Inst)"] + vars + ["(args : List[Value])"]).map(tm),
                    ),
                    body,
                  ),
                )
              },
            ]),
          ),
          solve(
            seq([
              @simp.rewrite_tac(ths(zeros_rws)),
              @tactics.repeat_tac(
                seq([
                  @tactics.conv_tac(@equal.changed_conv(@equal.top_depth_conv(x => @ind_types.match_conv(x)))),
                  @simp.rewrite_tac(ths(zeros_rws)),
                ]),
              ),
            ]),
          ),
          solve(
            seq([
              @tactics.repeat_tac(@tactics.gen_tac),
              @simp.rewrite_tac(ths([])),
              @tactics.repeat_tac(@tactics.strip_tac),
              @simp.asm_rewrite_tac(ths([@lists.thm("LENGTH")])),
            ]),
          ),
        ]),
      ),
    ])

  let specs_th = lemma(
    "crcbin_module_specs",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, \{natives} && \{loop_ty} → (∀ n : Num, specs_ok(n, crcbin_spec(inst), fs, tabs, inst))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("sl_funs_g")),
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([thm("crcbin_spec")])),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.strip_tac),
        @list.List([
          seq([
            subst_vars(),
            witnesses("[\{i32}]", "[\{i32}]", "(NIL : List[Valtype])", len_code, "(NIL : List[Value])"),
            parts(len_body, ["(p : \{w})", "(n : \{w})", "(R : \{rty})"], false),
          ]),
          seq([
            subst_vars(),
            witnesses("[\{i32}, \{i32}, \{i32}]", "(NIL : List[Valtype])", "(NIL : List[Valtype])", range_code, "(NIL : List[Value])"),
            parts(range_body, ["(idx : \{w})", "(lo : \{w})", "(hi : \{w})", "(R : \{rty})"], false),
          ]),
          seq([
            subst_vars(),
            witnesses("[\{i32}]", "[\{i32}]", locals17_tys, crc_code, zeros17),
            parts(crc_body, ["(p : \{w})", "(bs : \{lb})", "(fp : \{rty})"], true),
          ]),
        ]),
      ),
    ]),
  )

  // 5. Module triple for calling exported `crc32` (`call 2`)
  let pre_m = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs == APPEND(vs0, [\{i("p")}]) && lc == lc0 && \{mem("p", "bs", "fp", "h")}"
  let post_m = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs == APPEND(vs0, [\{i("crc32(bs)")}]) && lc == lc0 && \{mem("p", "bs", "fp", "h")}"
  let simple = seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @simp.rewrite_tac(ths([])),
    @tactics.repeat_tac(@tactics.strip_tac),
    subst_vars(),
    @tactics.try_tac(@tactics.exists_tac(tm("[\{i("(p : \{w})")}]"))),
    @tactics.try_tac(@tactics.exists_tac(tm("[\{i("crc32((bs : \{lb}))")}]"))),
    @simp.asm_rewrite_tac(ths([])),
  ])
  let call_th = @tactics.prove(
    tm(
      "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, ∀ p : \{w}, ∀ bs : \{lb}, ∀ fp : \{rty}, ∀ vs0 : List[Value], ∀ lc0 : List[Value], \{natives} && \{loop_ty} && val(p) + LENGTH(bs) <= 4294967296 && LENGTH(bs) < 2147483648 → sl_triple_m(fs, tabs, inst, \{pre_m}, [Call(2)], \{post_m}, NIL)",
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
      @tactics.exists_tac(tm("crcbin_spec((inst : Inst))")),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([@tactics.match_mp_tac(specs_th), @simp.asm_rewrite_tac(ths([]))]),
          seq([
            @tactics.match_mp_tac(thm("sl_conseq_g")),
            @tactics.exists_tac(tm(call_pre("(\{p_crc})", "vs0", "lc0"))),
            @tactics.exists_tac(tm(call_post("(\{q_crc})", "vs0", "lc0"))),
            @tactics.exists_tac(tm("(NIL : List[\{sassn}])")),
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                solve(seq([@tactics.match_mp_tac(thm("sl_call_g")), @tactics.match_accept_tac(crc_call)])),
                solve(simple),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  record("crcbin_call", call_th, kind="example")

  // 6. Closed adequacy theorem over `reduce_trans`, with no separation-logic assertions.
  prove_crc32bin_closed(call_th, natives, loop_ty)
}

///|
/// `crcbin_closed`: closed run-level theorem about the compiled MoonBit
/// `crc32` export (`call 2`). States directly on Wasm memory bytes
/// `before ++ serialise_i32(word(LENGTH(bs))) ++ bs ++ after` that every
/// reachable state either can take another step or terminates with
/// `crc32(bs)` on the stack and the entire memory, globals, functions,
/// tables, and caller locals preserved.
fn prove_crc32bin_closed(
  call_th : @kernel.Thm,
  natives : String,
  loop_ty : String,
) -> Unit raise {
  let w = w32
  let bytes = "List[\{w8}]"
  let i = (x : String) => "V_num(ConstInt32(\{x}))"
  let m0 = "EL((j : Num), s_mems((s : Wstore)))"
  let mem_ty = "(Limit_t, List[\{w8}])"
  let rest = "star(pts(0, (before : \{bytes})), pts(val((p : \{w})) + LENGTH((bs : \{bytes})), (after : \{bytes})))"
  let fp = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => gs == gvals((s : Wstore), (f : Wframe)) && ms == mem_length(\{m0}) && \{rest}(h)"

  let triple = @bool.ispecl(
    @list.List(
      [
        "(fs : List[Cl])",
        "s_tabs((s : Wstore))",
        "(inst : Inst)",
        "(p : \{w})",
        "(bs : \{bytes})",
        fp,
        "(vs0 : List[Value])",
        "f_locs((f : Wframe))",
      ].map(tm),
    ),
    call_th,
  )
  let triple = @equal.conv_rule(@equal.try_conv(@equal.redepth_conv(@equal.beta_conv)), triple)
  let args = @basics.strip_comb(@basics.dest_imp(@kernel.concl(triple)).1).1.to_array()
  let stack = "APPEND((vs0 : List[Value]), [\{i("(p : \{w})")}])"
  let adequate = @equal.conv_rule(
    @equal.try_conv(@equal.redepth_conv(@equal.beta_conv)),
    @bool.ispecl(
      @list.List(
        [
          tm("(fs : List[Cl])"),
          tm("s_tabs((s : Wstore))"),
          tm("(inst : Inst)"),
          args[3],
          tm("[Call(2)]"),
          args[5],
          tm("(j : Num)"),
          tm("(s : Wstore)"),
          tm("(f : Wframe)"),
          tm(stack),
          tm("(s2 : Wstore)"),
          tm("(f2 : Wframe)"),
          tm("(es2 : List[Einstr])"),
        ],
      ),
      thm("sl_triple_m_adequate_whole"),
    ),
  )

  let layout = "APPEND((before : \{bytes}), APPEND(serialise_i32(word(LENGTH((bs : \{bytes})))), APPEND(bs, (after : \{bytes}))))"

  let mem_layout = lemma(
    "crcbin_mem_layout",
    "∀ p : \{w}, ∀ bs : \{bytes}, ∀ before : \{bytes}, ∀ after : \{bytes}, ∀ m : \{mem_ty}, 4 <= val(p) && LENGTH(before) + 4 == val(p) → (star(pts(val(p), bs), star(pts(val(word_sub(p, word(4))), serialise_i32(word(LENGTH(bs)))), \{rest}), heap_of(m)) == (SND(m) == \{layout}))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have(
        "val(word_sub((p : \{w}), word(4))) == val(p) - 4",
        seq([
          @simp.rewrite_tac(ths([@words.thm("VAL_WORD_SUB_CASES"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")])),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @simp.asm_rewrite_tac(ths([])),
        ]),
      ),
      have(
        "star(pts(val((p : \{w})), (bs : \{bytes})), star(pts(val(word_sub(p, word(4))), serialise_i32(word(LENGTH(bs)))), \{rest})) == pts(0, \{layout})",
        seq([
          @simp.rewrite_tac(
            ths([
              thm("pts_split"),
              @arith.thm("ADD_CLAUSES"),
              thm("serialise_i32_length"),
            ]),
          ),
          have("LENGTH((before : \{bytes})) == val((p : \{w})) - 4", @int.asm_arith_tac),
          have("(val((p : \{w})) - 4) + 4 == val(p)", @int.asm_arith_tac),
          @simp.asm_rewrite_tac(ths([])),
          @simp.rewrite_tac(ths([thm("star_assoc"), thm("star_comm"), thm("star_left_comm")])),
        ]),
      ),
      @simp.asm_rewrite_tac(ths([])),
      @simp.rewrite_tac(ths([thm("pts"), thm("heap_of_pts_heap"), thm("pts_heap_eq")])),
    ]),
  )

  let _ = lemma(
    "crcbin_closed",
    "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, ∀ p : \{w}, ∀ bs : \{bytes}, ∀ before : \{bytes}, ∀ after : \{bytes}, ∀ vs0 : List[Value], ∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], \{natives} && \{loop_ty} && s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s, f) && 4 <= val(p) && val(p) + LENGTH(bs) <= 4294967296 && LENGTH(bs) < 2147483648 && SND(EL(j, s_mems(s))) == \{layout} && LENGTH(before) + 4 == val(p) && reduce_trans((s, f, APPEND(MAP(v_to_e, \{stack}), [Basic(Call(2))])), (s2, f2, es2)) → (es2 == MAP(v_to_e, APPEND(vs0, [\{i("crc32(bs)")}])) && s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst && f_locs(f2) == f_locs(f) && gvals(s2, f2) == gvals(s, f) && SND(EL(j, s_mems(s2))) == \{layout}) || (∃ s3 : Wstore, ∃ f3 : Wframe, ∃ es3 : List[Einstr], reduce(s2, f2, es2, s3, f3, es3))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have(
        "∀ m : \{mem_ty}, star(pts(val((p : \{w})), (bs : \{bytes})), star(pts(val(word_sub(p, word(4))), serialise_i32(word(LENGTH(bs)))), \{rest}), heap_of(m)) == (SND(m) == \{layout})",
        seq([
          @tactics.gen_tac,
          @tactics.match_mp_tac(mem_layout),
          @simp.asm_rewrite_tac(ths([])),
        ]),
      ),
      @tactics.mp_tac(triple),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@simp.asm_rewrite_tac(ths([])), @tactics.disch_tac]),
      ),
      @tactics.mp_tac(adequate),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                solve(@simp.asm_rewrite_tac(ths([@lists.thm("MAP")]))),
                solve(
                  seq([
                    @simp.rewrite_tac(ths([@equal.gsym(thm("star_assoc")), thm("star_pure_r"), @class.thm("ETA_AX")])),
                    @simp.asm_rewrite_tac(ths([thm("star_assoc")])),
                  ]),
                ),
              ]),
            ),
          ]),
          @tactics.thenl(
            @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
            @list.List([
              seq([
                @tactics.rule_assum_tac(
                  @simp.rewrite_rule(ths([@equal.gsym(thm("star_assoc")), thm("star_pure_r"), @class.thm("ETA_AX")])),
                ),
                @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("star_assoc")]))),
                @tactics.repeat_tac(
                  @tactics.first_x_assum(th =>
                    if @basics.is_conj(@kernel.concl(th)) {
                      @tactics.strip_assume_tac(th)
                    } else {
                      @tactics.no_tac
                    }
                  ),
                ),
                @tactics.disj1_tac,
                @simp.asm_rewrite_tac(ths([])),
                @tactics.mp_tac(
                  @bool.ispecl(
                    @list.List(
                      [
                        "(p : \{w})",
                        "(bs : \{bytes})",
                        "(before : \{bytes})",
                        "(after : \{bytes})",
                        "EL((j : Num), s_mems((s2 : Wstore)))",
                      ].map(tm),
                    ),
                    mem_layout,
                  ),
                ),
                @simp.asm_rewrite_tac(ths([])),
              ]),
              seq([
                @tactics.disj2_tac,
                @tactics.exists_tac(tm("(s3 : Wstore)")),
                @tactics.exists_tac(tm("(f3 : Wframe)")),
                @tactics.exists_tac(tm("(es3 : List[Einstr])")),
                @tactics.first_assum(th => @tactics.accept_tac(th)),
              ]),
            ]),
          ),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
fn build_crc32bin_theory() -> Unit raise {
  section("Signed comparisons and bit steps (crc32_proof_test.mbt)")
  prove_crc32bin_facts()
  section("Loading a byte of a MoonBit Bytes (crc32_proof_test.mbt)")
  prove_crc32bin_byte_load()
  section("The compiled MoonBit crc32 module (crc32_proof_test.mbt)")
  prove_crc32bin_module()
}

///|
test "crc32bin proofs are closed, axiom-clean, and preserve core logic listing" {
  @crc32.load()
  let core = @logic.listing_json()
  let ext = crc32bin_extension()
  @testkit.check_axioms()
  assert_eq(@logic.listing_json(), core)
  assert_eq(crc32bin_export_name, "crc32")
  assert_eq(crc32bin_export_index, 2)
  assert_eq(crc32bin_func_indices, [0, 1, 2])
  assert_eq(crc32bin_memory_min, 1)
  assert_true(crc32bin_memory_max is None)
  assert_eq(crc32bin_data_0_offset, 10000)
  assert_eq(crc32bin_data_0_bytes.length(), 24)
  assert_eq(crc32bin_type_params, [["i32"], ["i32", "i32", "i32"], ["i32", "i32"]])
  assert_eq(crc32bin_type_results, [["i32"], [], ["i32"]])
  assert_eq(crc32bin_func_0_params, ["i32"])
  assert_eq(crc32bin_func_0_results, ["i32"])
  assert_eq(crc32bin_func_0_locals.length(), 0)
  assert_eq(crc32bin_func_1_params, ["i32", "i32", "i32"])
  assert_eq(crc32bin_func_1_results.length(), 0)
  assert_eq(crc32bin_func_1_locals.length(), 0)
  assert_eq(crc32bin_func_2_params, ["i32"])
  assert_eq(crc32bin_func_2_results, ["i32"])
  assert_eq(crc32bin_func_2_locals.length(), 17)
  for name in ext.names() {
    assert_true(@kernel.hyp(@logic.thm(name)).is_empty(), msg=name)
  }
}

///|
/// Non-vacuity check: execute the actual compiled 3-function Wasm module in the
/// HOL Light kernel evaluator (`@wasm.run`) on concrete memories (`b""` and
/// `b"a"`) and discharge every single hypothesis of `crcbin_closed`.
test "crcbin_closed non-vacuity on concrete runs" {
  let _ = crc32bin_extension()
  @testkit.check_axioms()
  let i32 = "T_num(T_i32)"
  let types = "[Tf([\{i32}], [\{i32}]), Tf([\{i32}, \{i32}, \{i32}], NIL), Tf([\{i32}, \{i32}], [\{i32}])]"
  let inst = "Inst(\{types}, [0, 1, 2], NIL, [0], NIL, NIL, NIL)"
  let locals17 = "[" + Array::make(17, i32).join(", ") + "]"
  let body0 = @term_syntax.print_term(@wasm.code_of_wat(crc32bin_func_0_wat))
  let body1 = @term_syntax.print_term(@wasm.code_of_wat(crc32bin_func_1_wat))
  let body2 = @term_syntax.print_term(@wasm.code_of_wat(crc32bin_func_2_wat))
  let fs = "[" +
    "Func_native(\{inst}, Tf([\{i32}], [\{i32}]), NIL, \{body0}), " +
    "Func_native(\{inst}, Tf([\{i32}, \{i32}, \{i32}], NIL), NIL, \{body1}), " +
    "Func_native(\{inst}, Tf([\{i32}], [\{i32}]), \{locals17}, \{body2})]"

  let byte = (n : Int) => "(word(\{n}) : Word[8])"
  let before = "[\{byte(0xAA)}, \{byte(0xBB)}, \{byte(0xCC)}, \{byte(0xDD)}]"
  let after = "[\{byte(0xEE)}, \{byte(0xFF)}]"
  let frame = "Wframe([V_num(ConstInt32(word(77)))], \{inst})"
  let conv = @wasm.compute_conv(
    [
      thm("globs_ok"),
      thm("gvals"),
      @bool.conjunct1(@arith.thm("LT")),
    ] +
    @logic.program_defs(),
  )

  for tc in [([], "0"), ([0x61], "3904355907")] {
    let (data_bytes, expected_r) = tc
    let bs = if data_bytes.is_empty() {
      "(NIL : List[Word[8]])"
    } else {
      "[" + data_bytes.map(byte).join(", ") + "]"
    }
    let mem_bytes = "[" +
      ([0xAA, 0xBB, 0xCC, 0xDD, data_bytes.length(), 0, 0, 0] + data_bytes + [0xEE, 0xFF])
      .map(byte)
      .join(", ") +
      "]"
    let store = "Wstore(\{fs}, NIL, [(Limit_t(0, NONE), \{mem_bytes})], NIL, NIL, NIL)"
    let start_cfg = tm(
      "(\{store}, \{frame}, [Basic(EConstNum(ConstInt32(word(8)))), Basic(Call(2))])",
    )
    let run = @wasm.run(start_cfg)
    assert_true(@kernel.hyp(run).is_empty())
    let end_cfg = @kernel.rand(@kernel.concl(run))
    let expected_end = tm(
      "(\{store}, \{frame}, [Basic(EConstNum(ConstInt32(word(\{expected_r}))))])",
    )
    assert_true(
      @basics.aconv(end_cfg, expected_end),
      msg="len=\{data_bytes.length()}: got " + @term_syntax.print_term(end_cfg),
    )

    let inst_closed = @bool.ispecl(
      @list.List(
        [
          fs,
          inst,
          store,
          frame,
          "0",
          "(word(8) : Word[32])",
          bs,
          before,
          after,
          "(NIL : List[Value])",
          store,
          frame,
          "[Basic(EConstNum(ConstInt32(word(\{expected_r}))))]",
        ].map(tm),
      ),
      thm("crcbin_closed"),
    )
    let (hyps_tm, _) = @basics.dest_imp(@kernel.concl(inst_closed))
    let parts = []
    let mut cur = hyps_tm
    while @basics.is_conj(cur) {
      let (a, b) = @basics.dest_conj(cur)
      parts.push(a)
      cur = b
    }
    parts.push(cur)
    let proved = []
    for k, h in parts {
      if k == parts.length() - 1 {
        let eq_cfg = @kernel.eq_mp(
          @equal.sym(
            @simp.rewrite_conv(
              ths([@lists.thm("APPEND"), @lists.thm("MAP"), @wasm.thm("v_to_e")]),
            )(h),
          ),
          run,
        )
        proved.push(eq_cfg)
      } else {
        proved.push(@bool.eqt_elim(conv(h)))
      }
    }
    let mut all_hyps = proved[proved.length() - 1]
    for idx = proved.length() - 2; idx >= 0; idx = idx - 1 {
      all_hyps = @bool.conj(proved[idx], all_hyps)
    }
    let derived = @bool.mp(inst_closed, all_hyps)
    assert_true(@kernel.hyp(derived).is_empty())
  }
}

///|
test "the crc32bin theory listing" (t : @test.Test) {
  t.write(crc32bin_extension().listing())
  t.snapshot(filename="theory.md")
}

///|
test "the crc32bin theory as data" (t : @test.Test) {
  t.write(crc32bin_extension().listing_json())
  t.snapshot(filename="theory.json")
}

///|
test "what each crc32bin theorem depends on" (t : @test.Test) {
  t.write(crc32bin_extension().dependencies())
  t.snapshot(filename="dependencies.md")
}

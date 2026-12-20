// One-byte accesses. A packed store truncates its operand, a packed
// unsigned load zero-extends it. Both keep the rest of the slice framed.

///|
fn prove_bytes() -> Unit raise {
  let rw = (ts : Array[@kernel.Thm]) => @simp.rewrite_tac(ths(ts))
  let four = arith("4 == SUC(SUC(SUC(SUC(0))))")
  let unpack = lemma(
    "load8_zx",
    "∀ b : Word[8], deserialise_i32(sign_extend(U, 4, [b])) == word_zx(b)",
    seq([
      @tactics.gen_tac,
      @tactics.subst1_tac(four),
      rw(
        [
          "sign_extend", "bytes_takefill", "takefill", "deserialise_i32", "num_of_bytes",
          "zero_byte",
        ].map(@wasm.thm) +
        [
          @words.thm("VAL_WORD_0"),
          @arith.thm("MULT_CLAUSES"),
          @arith.thm("ADD_CLAUSES"),
          @words.thm("word_zx"),
        ],
      ),
    ]),
  )
  let pack = lemma(
    "store8_low",
    "∀ x : Word[32], bytes_takefill(zero_byte, tp_num_length(Tp_i8), serialise_i32(x)) == [word_zx(x)]",
    rw([
      @wasm.thm("tp_num_length"),
      four,
      arith("1 == SUC(0)"),
      @wasm.thm("serialise_i32"),
      @wasm.thm("le_bytes"),
      @wasm.thm("bytes_takefill"),
      @wasm.thm("takefill"),
      @words.thm("word_zx"),
    ]),
  )
  let cons = lemma(
    "pts_cons_byte",
    "∀ a : Num, ∀ b : Word[8], ∀ bs : List[Word[8]], pts(a, CONS(b, bs)) == star(pts(a, [b]), pts(a + 1, bs))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.mp_tac(
        readonly_inst(thm("pts_split"), [
          "(a : Num)", "[(b : Word[8])]", "(bs : List[Word[8]])",
        ]),
      ),
      rw([@lists.thm("APPEND"), @lists.thm("LENGTH")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let focus = lemma(
    "pts_byte_focus",
    "∀ a : Num, ∀ ys : List[Word[8]], ∀ b : Word[8], ∀ zs : List[Word[8]], pts(a, APPEND(ys, CONS(b, zs))) == star(pts(a + LENGTH(ys), [b]), star(pts(a, ys), pts(a + LENGTH(ys) + 1, zs)))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      rw([thm("pts_split")]),
      @tactics.conv_tac(
        @equal.land_conv(@equal.rand_conv(@simp.rewr_conv(cons))),
      ),
      @tactics.match_accept_tac(thm("star_left_comm")),
    ]),
  )
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ a : Num, ∀ ys : List[Word[8]], ∀ b : Word[8], ∀ zs : List[Word[8]], ∀ fp : \{rty}, ∀ k : Word[32], ∀ al : Num, ∀ off : Num, "
  let at = "val(k) + off == a + LENGTH(ys)"
  let addr = @kernel.assume_rule(
    tm(
      "val((k : Word[32])) + (off : Num) == (a : Num) + LENGTH((ys : List[Word[8]]))",
    ),
  )
  let frame = "(vs0 : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs0 == (v : List[Value]) && ls == (l : List[Value]) && star(star(pts((a : Num), (ys : List[Word[8]])), pts(a + LENGTH(ys) + 1, (zs : List[Word[8]]))), (fp : \{rty})(gs, ms), h)"
  let slice = (b : String) => {
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => star(pts(a, APPEND(ys, CONS(\{b}, zs))), fp(gs, ms), h)"
  }
  let rules = [
    focus,
    thm("star_assoc"),
    thm("star_pure_r"),
    @class.thm("ETA_AX"),
    addr,
    pack,
    unpack,
  ]
  let ent = seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    rw([thm("st"), thm("star_pure_r"), @class.thm("ETA_AX")]),
    @tactics.repeat_tac(@tactics.strip_tac),
    subst_vars(),
    @tactics.try_tac(@tactics.exists_tac(tm("(v : List[Value])"))),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths(rules))),
    rw(rules),
    @simp.asm_rewrite_tac(ths([])),
  ])
  let split = (base : String, args : Array[String]) => {
    let inst = readonly_inst(
      thm(base),
      [frame, "(k : Word[32])"] + args + ["[(b : Word[8])]"],
    )
    let parts = args_of(@basics.dest_imp(@kernel.concl(inst)).1, "sl_triple", 3).unwrap()
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.match_mp_tac(thm("sl_conseq")),
      @tactics.exists_tac(parts[0]),
      @tactics.exists_tac(parts[2]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(
            seq([
              @tactics.match_mp_tac(inst),
              rw([@lists.thm("LENGTH"), @wasm.thm("tp_num_length")]),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
            ]),
          ),
          solve(ent),
        ]),
      ),
    ])
  }
  let _ = lemma(
    "st_load_byte_split",
    vars +
    "\{at} → sl_triple(st(APPEND(v, [V_num(ConstInt32(k))]), l, \{slice("b")}), [Load(T_i32, SOME((Tp_i8, U)), al, off)], st(APPEND(v, [V_num(ConstInt32(word_zx(b)))]), l, \{slice("b")}))",
    split("sl_load_packed_i32", ["(al : Num)", "(off : Num)", "Tp_i8", "U"]),
  )
  let _ = lemma(
    "st_store_byte_split",
    vars +
    "∀ x : Word[32], \{at} → sl_triple(st(APPEND(v, [V_num(ConstInt32(k)), V_num(ConstInt32(x))]), l, \{slice("b")}), [Store(T_i32, SOME(Tp_i8), al, off)], st(v, l, \{slice("word_zx(x)")}))",
    split("sl_store_packed_i32", [
      "(al : Num)", "(off : Num)", "Tp_i8", "(x : Word[32])",
    ]),
  )
}

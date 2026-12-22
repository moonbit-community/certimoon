///|
fn define_tables() -> Unit raise {
  def(
    "len_base", "len_base == [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]",
  )
  def(
    "len_extra", "len_extra == [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]",
  )
  def(
    "dist_base", "dist_base == [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577]",
  )
  def(
    "dist_extra", "dist_extra == [0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13]",
  )
  def(
    "cl_order", "cl_order == [16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]",
  )
  def(
    "length_formula",
    "length_formula(i) == (if i < 8 { (3 + i, 0) } else { if i == 28 { (258, 0) } else { (3 + (4 + MOD(i, 4)) * EXP(2, DIV(i, 4) - 1), DIV(i, 4) - 1) } })",
    doc="The length index is the decoded symbol minus 257.",
  )
  def(
    "distance_formula", "distance_formula(i) == (if i < 4 { (1 + i, 0) } else { (1 + (2 + MOD(i, 2)) * EXP(2, DIV(i, 2) - 1), DIV(i, 2) - 1) })",
  )
  def(
    "cl_formula", "cl_formula(i) == (if i < 3 { 16 + i } else { if i == 3 { 0 } else { if MOD(i, 2) == 0 { 6 + DIV(i, 2) } else { 9 - DIV(i, 2) } } })",
  )
  let defs = [
    "length_formula", "distance_formula", "cl_formula", "len_base", "len_extra",
    "dist_base", "dist_extra", "cl_order",
  ].map(@logic.thm)
  let _ = lemma(
    "rfc_table_sizes",
    "LENGTH(len_base) == 29 && LENGTH(len_extra) == 29 && LENGTH(dist_base) == 30 && LENGTH(dist_extra) == 30 && LENGTH(cl_order) == 19",
    seq([
      rw(defs + [@lists.thm("LENGTH")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  // Turn the universal bound into one ground kernel goal per index.
  for
    (name, size, entries) in [
      ("length_formula", 29, "(EL(i, len_base), EL(i, len_extra))"),
      ("distance_formula", 30, "(EL(i, dist_base), EL(i, dist_extra))"),
      ("cl_formula", 19, "EL(i, cl_order)"),
    ] {
    ignore(
      lemma(
        name + "_correct",
        "∀ i : Num, i < \{size} → \{name}(i) == \{entries}",
        seq([
          @tactics.conv_tac(@calc_num.expand_cases_conv),
          rw(defs),
          @tactics.conv_tac(
            @equal.repeatc(
              @equal.changed_conv(
                @equal.thenc(
                  @simp.rewrite_conv(ths([@lists.thm("EL_CONS")])),
                  @calc_num.num_reduce_conv,
                ),
              ),
            ),
          ),
          rw([]),
        ]),
        kind="theorem",
      ),
    )
  }
  // Pair equality lifts to every possible extra-bit value, without
  // enumerating thousands of separate instances of the same addition.
  for
    (name, size, table) in [
      ("length_formula", 29, "len"),
      ("distance_formula", 30, "dist"),
    ] {
    ignore(
      lemma(
        name + "_extra",
        "∀ i : Num, ∀ x : Num, i < \{size} → ((x < EXP(2, SND(\{name}(i)))) == (x < EXP(2, EL(i, \{table}_extra)))) && FST(\{name}(i)) + x == EL(i, \{table}_base) + x",
        seq([
          @tactics.repeat_tac(@tactics.strip_tac),
          @simp.asm_simp_tac(
            ths([
              @logic.thm(name + "_correct"),
              @pair.thm("FST"),
              @pair.thm("SND"),
            ]),
          ),
        ]),
      ),
    )
  }
}

///|
fn define_dynamic() -> Unit raise {
  def(
    "fixed_litlen_lengths", "fixed_litlen_lengths == APPEND(REPLICATE(144, 8), APPEND(REPLICATE(112, 9), APPEND(REPLICATE(24, 7), REPLICATE(8, 8))))",
  )
  def("fixed_dist_lengths", "fixed_dist_lengths == REPLICATE(32, 5)")
  // Invert the transmitted permutation. The suffix omitted by HCLEN is zero.
  prim(
    "cl_width",
    (
      $|(cl_width : (\{ns}, \{bs}, Num, Num, Num) -> Num)(NIL, input, p, n, sym) == 0 &&
      #|cl_width(CONS(x, xs), input, p, n, sym) ==
      #|  (if n == 0 { 0 } else { if x == sym { le_bits(input, p, 3) } else {
      #|    cl_width(xs, input, p + 3, n - 1, sym) } })
    ),
    on="list",
  )
  def(
    "cl_lengths", "cl_lengths(input, p, n) == list_of_seq((i : Num) => cl_width(cl_order, input, p, n, i), 19)",
  )
  def(
    "length_run",
    (
      $|length_run((input : \{bs}), (lens : \{ns}), sym, q) ==
      #|  (if q == 0 { (0, 0, 0) } else {
      #|   if sym < 16 { (q, 1, sym) } else {
      #|   if sym == 16 && !(LENGTH(lens) == 0) && in_bits(input, q, 2) {
      #|     (q + 2, 3 + le_bits(input, q, 2), LAST(lens))
      #|   } else { if sym == 17 && in_bits(input, q, 3) {
      #|     (q + 3, 3 + le_bits(input, q, 3), 0)
      #|   } else { if sym == 18 && in_bits(input, q, 7) {
      #|     (q + 7, 11 + le_bits(input, q, 7), 0)
      #|   } else { (0, 0, 0) } } } } })
    ),
    doc="The fields are the next cursor, repetition count and width. A zero count signals an invalid run.",
  )
  def(
    "read_run", "read_run(input, lens, token) == length_run(input, lens, FST(token), SND(token))",
  )
  prim(
    "expand",
    (
      $|(expand : (Num, Num, \{ns}, \{bs}, Num, \{ns}) -> (Num, \{ns}))(0, target, tree, input, p, lens) ==
      #|  (if LENGTH(lens) == target { (p, lens) } else { (0, NIL) }) &&
      #|expand(SUC(n), target, tree, input, p, lens) ==
      #|  (if LENGTH(lens) == target { (p, lens) } else {
      #|    ((run : (Num, Num, Num)) =>
      #|      if FST(SND(run)) == 0 || target < LENGTH(lens) + FST(SND(run)) { (0, NIL) } else {
      #|        expand(n, target, tree, input, FST(run), APPEND(lens, REPLICATE(FST(SND(run)), SND(SND(run)))))
      #|      })(read_run(input, lens, decode_symbol(input, p, tree, 7)))
      #|  })
    ),
    doc="Expand both alphabets together. A run may straddle their boundary. Every accepted symbol contributes at least one width.",
  )
  for
    (name, zero, succ) in [
      ("widths_take", "NIL", "CONS(HD(xs), widths_take(n, TL(xs)))"),
      ("widths_drop", "xs", "widths_drop(n, TL(xs))"),
    ] {
    prim(
      name,
      "(\{name} : (Num, \{ns}) -> \{ns})(0, xs) == \{zero} && \{name}(SUC(n), xs) == \{succ}",
    )
  }
  def(
    "dynamic_trees",
    (
      #|dynamic_trees(nll, expanded) ==
      #|  (if FST(expanded) == 0 { (0, NIL, NIL) } else {
      #|    (FST(expanded), widths_take(nll, SND(expanded)), widths_drop(nll, SND(expanded))) })
    ),
  )
  def(
    "expand_trees",
    (
      #|expand_trees(input, p, nll, nd, tree) ==
      #|  (if 286 < nll || 32 < nd || !valid_code_tree(tree) { (0, NIL, NIL) } else {
      #|    dynamic_trees(nll, expand(nll + nd, nll + nd, tree, input, p, NIL)) })
    ),
  )
  def(
    "dynamic_header",
    (
      #|dynamic_header(input, p, ncl) ==
      #|  (if in_bits(input, p, 14 + 3 * ncl) {
      #|    expand_trees(input, p + 14 + 3 * ncl, 257 + le_bits(input, p, 5),
      #|      1 + le_bits(input, p + 5, 5), cl_lengths(input, p + 14, ncl))
      #|  } else { (0, NIL, NIL) })
    ),
  )
}

///|
fn define_commands() -> Unit raise {
  @logic.datatype("phase", [("Header", []), ("Tokens", ["Bool", ns, ns])])
  @logic.datatype("zState", [("ZState", ["Num", bs, "Phase"])])
  @logic.datatype("decodeResult", [
    ("Ok", [bs, "Num"]),
    ("Invalid", []),
    ("OutputFull", []),
    ("UnsupportedDictionary", []),
    ("Exhausted", []),
    ("NeedDictionary", ["Num"]),
    ("WrongDictionary", ["Num"]),
    ("ChecksumMismatch", []),
  ])
  @logic.datatype("stepResult", [
    ("Next", ["ZState"]),
    ("Halt", ["DecodeResult"]),
  ])
  for (name, rhs) in [("cursor", "p"), ("history", "hist"), ("zphase", "ph")] {
    prim(name, "\{name}(ZState(p, hist, ph)) == \{rhs}", on="zState")
  }
  def("produced", "produced(s) == LENGTH(history(s))")
  def("initial_state", "initial_state(p) == ZState(p, NIL, Header)")
  def(
    "bad_command",
    "bad_command == (false, initial_state(0))",
    doc="A command returns a final flag and a prospective state. Cursor zero can never advance a natural cursor and denotes rejection.",
  )
  prim(
    "stored_bytes",
    (
      $|(stored_bytes : (Num, \{bs}, Num, \{bs}) -> \{bs})(0, input, i, hist) == hist &&
      #|stored_bytes(SUC(n), input, i, hist) == stored_bytes(n, input, i + 1, CONS(EL(i, input), hist))
    ),
  )
  def(
    "stored_command",
    (
      #|stored_command(input, q, hist, last, n) ==
      #|  (if in_bits(input, q, 32 + 8 * n) && n + le_bits(input, q + 16, 16) == 65535 {
      #|    (last, ZState(q + 32 + 8 * n, stored_bytes(n, input, DIV(q, 8) + 4, hist), Header))
      #|  } else { bad_command })
    ),
  )
  def(
    "dynamic_command",
    (
      #|dynamic_command(hist, last, trees) ==
      #|  (if FST(trees) == 0 { bad_command } else {
      #|    if valid_litlen_tree(FST(SND(trees))) && valid_distance_tree(SND(SND(trees))) {
      #|      (false, ZState(FST(trees), hist, Tokens(last, FST(SND(trees)), SND(SND(trees)))))
      #|    } else { bad_command } })
    ),
  )
  def(
    "block_command",
    (
      #|block_command(input, p, hist, last, tag) ==
      #|  (if tag == 0 {
      #|     if in_bits(input, align_byte(p), 32) {
      #|       stored_command(input, align_byte(p), hist, last, le_bits(input, align_byte(p), 16))
      #|     } else { bad_command }
      #|   } else { if tag == 1 {
      #|     (false, ZState(p, hist, Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)))
      #|   } else { if tag == 2 && in_bits(input, p, 14) {
      #|     dynamic_command(hist, last, dynamic_header(input, p, 4 + le_bits(input, p + 10, 4)))
      #|   } else { bad_command } } })
    ),
  )
  define_seed_copy()
  def(
    "match_command",
    (
      #|match_command(seed, window, hist, ph, q, n, d) ==
      #|  (if 1 <= d && d <= LENGTH(hist) + LENGTH(seed) && d <= window {
      #|    (false, ZState(q, seed_copy(n, d, hist, seed), ph))
      #|  } else { bad_command })
    ),
  )
  def(
    "distance_command",
    (
      #|distance_command(seed, window, input, hist, ph, n, tok) ==
      #|  (if SND(tok) == 0 || 30 <= FST(tok) { bad_command } else {
      #|    ((k : Num) => if in_bits(input, SND(tok), k) {
      #|      match_command(seed, window, hist, ph, SND(tok) + k, n,
      #|        EL(FST(tok), dist_base) + le_bits(input, SND(tok), k))
      #|    } else { bad_command })(EL(FST(tok), dist_extra)) })
    ),
  )
  def(
    "length_command",
    (
      #|length_command(seed, window, input, q, hist, ph, dlens, i) ==
      #|  ((k : Num) => if in_bits(input, q, k) {
      #|    distance_command(seed, window, input, hist, ph, EL(i, len_base) + le_bits(input, q, k),
      #|      decode_symbol(input, q + k, dlens, 15))
      #|  } else { bad_command })(EL(i, len_extra))
    ),
    doc="Entry 27 admits all five extra bits, including 31. Both 284 plus 31 and 285 encode a length of 258.",
  )
  def(
    "token_command",
    (
      #|token_command(seed, window, input, hist, last, ll, dlens, tok) ==
      #|  (if SND(tok) == 0 || 285 < FST(tok) { bad_command } else {
      #|   if FST(tok) < 256 {
      #|     (false, ZState(SND(tok), CONS(word(FST(tok)), hist), Tokens(last, ll, dlens)))
      #|   } else { if FST(tok) == 256 { (last, ZState(SND(tok), hist, Header)) } else {
      #|     length_command(seed, window, input, SND(tok), hist, Tokens(last, ll, dlens), dlens, FST(tok) - 257)
      #|   } } })
    ),
  )
  prim(
    "phase_command",
    (
      $|phase_command(Header, (seed : \{bs}), (window : Num), input, p, hist) ==
      #|  (if in_bits(input, p, 3) {
      #|    block_command(input, p + 3, hist, stream_bit(input, p) == 1, le_bits(input, p + 1, 2))
      #|  } else { bad_command }) &&
      #|phase_command(Tokens(last, ll, dlens), seed, window, input, p, hist) ==
      #|  token_command(seed, window, input, hist, last, ll, dlens, decode_symbol(input, p, ll, 15))
    ),
    on="phase",
  )
  def(
    "command", "command(window, input, s) == phase_command(zphase(s), NIL, window, input, cursor(s), history(s))",
  )
}

///|
fn define_walk() -> Unit raise {
  prim(
    "within_limit",
    "within_limit(NONE, (n : Num)) == true && within_limit(SOME(c), n) == (n <= c)",
    on="option",
  )
  def(
    "advances",
    "advances((input : \{bs}), s, t) == (cursor(s) < cursor(t) && cursor(t) <= 8 * LENGTH(input) && produced(s) <= produced(t))",
  )
  def(
    "commit_command",
    (
      #|commit_command(limit, input, s, last, t) ==
      #|  (if !advances(input, s, t) { Halt(Invalid) } else {
      #|    if !within_limit(limit, produced(t)) { Halt(OutputFull) } else {
      #|      if last { Halt(Ok(REVERSE(history(t)), cursor(t))) } else { Next(t) }
      #|    } })
    ),
    doc="Validate one entire command before checking its resulting length. No partial command is committed. A zero-byte EOB at exact capacity still succeeds.",
  )
  def(
    "step", "step(limit, window, input, s) == ((cmd : (Bool, ZState)) => commit_command(limit, input, s, FST(cmd), SND(cmd)))(command(window, input, s))",
  )
  prim(
    "resume_walk",
    "resume_walk(Next(t), (run : (ZState) -> DecodeResult)) == run(t) && resume_walk(Halt(r), run) == r",
    on="stepResult",
  )
  prim(
    "walk",
    (
      $|(walk : (Num, Option[Num], Num, \{bs}, ZState) -> DecodeResult)(0, limit, window, input, s) == Exhausted &&
      #|walk(SUC(n), limit, window, input, s) ==
      #|  resume_walk(step(limit, window, input, s), (t : ZState) => walk(n, limit, window, input, t))
    ),
  )
  def(
    "inflate_raw",
    "inflate_raw(limit, window, (input : \{bs}), p) == walk(1 + (8 * LENGTH(input) - p), limit, window, input, initial_state(p))",
    doc="Raw DEFLATE returns the end bit position. RFC 1950 framing converts it to a consumed byte count after checking the trailer.",
  )
}

///|
fn define_tables() -> Unit raise {
  lift_len_base()
  lift_len_extra()
  lift_dist_base()
  lift_dist_extra()
  lift_cl_order()
  lift_length_formula(doc="The length index is the decoded symbol minus 257.")
  lift_distance_formula()
  lift_cl_formula()
  let defs = [
    "length_formula", "distance_formula", "cl_formula", "len_base", "len_extra",
    "dist_base", "dist_extra", "cl_order",
  ].map(@logic.thm)
  let _ = lemma_q(
    "rfc_table_sizes",
    q(
      (
        #|LENGTH(len_base) == 29 && LENGTH(len_extra) == 29 && LENGTH(dist_base) == 30 &&
        #|  LENGTH(dist_extra) == 30 && LENGTH(cl_order) == 19
      ),
    ),
    seq([
      rw(defs + [@lists.thm("LENGTH")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  // Turn the universal bound into one ground kernel goal per index.
  for
    (name, stmt) in [
      (
        "length_formula",
        q(
          "∀ i : Num, i < 29 → length_formula(i) == (EL(i, len_base), EL(i, len_extra))",
        ),
      ),
      (
        "distance_formula",
        q(
          (
            #|∀ i : Num,
            #|  i < 30 →
            #|  distance_formula(i) == (EL(i, dist_base), EL(i, dist_extra))
          ),
        ),
      ),
      (
        "cl_formula",
        q("∀ i : Num, i < 19 → cl_formula(i) == EL(i, cl_order)"),
      ),
    ] {
    ignore(
      lemma_q(
        name + "_correct",
        stmt,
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
    (name, stmt) in [
      (
        "length_formula",
        q(
          (
            #|∀ i : Num, ∀ x : Num,
            #|  i < 29 →
            #|  ((x < EXP(2, SND(length_formula(i)))) == (x < EXP(2, EL(i, len_extra)))) &&
            #|    FST(length_formula(i)) + x == EL(i, len_base) + x
          ),
        ),
      ),
      (
        "distance_formula",
        q(
          (
            #|∀ i : Num, ∀ x : Num,
            #|  i < 30 →
            #|  ((x < EXP(2, SND(distance_formula(i)))) == (x < EXP(2, EL(i, dist_extra)))) &&
            #|    FST(distance_formula(i)) + x == EL(i, dist_base) + x
          ),
        ),
      ),
    ] {
    ignore(
      lemma_q(
        name + "_extra",
        stmt,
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
  def_q(
    "fixed_litlen_lengths",
    q(
      (
        #|fixed_litlen_lengths ==
        #|  APPEND(REPLICATE(144, 8),
        #|  APPEND(REPLICATE(112, 9), APPEND(REPLICATE(24, 7), REPLICATE(8, 8))))
      ),
    ),
  )
  def_q("fixed_dist_lengths", q("fixed_dist_lengths == REPLICATE(32, 5)"))
  // Invert the transmitted permutation. The suffix omitted by HCLEN is zero.
  prim_q(
    "cl_width",
    q(
      (
        #|(cl_width : (List[Num], List[Word[8]], Num, Num, Num) -> Num)(NIL, input, p, n, sym) == 0 &&
        #|cl_width(CONS(x, xs), input, p, n, sym) ==
        #|  (if n == 0 { 0 } else { if x == sym { le_bits(input, p, 3) } else {
        #|    cl_width(xs, input, p + 3, n - 1, sym) } })
      ),
    ),
    on="list",
  )
  def_q(
    "cl_lengths",
    q(
      (
        #|cl_lengths(input, p, n) ==
        #|  list_of_seq((i : Num) => cl_width(cl_order, input, p, n, i), 19)
      ),
    ),
  )
  def_q(
    "length_run",
    q(
      (
        #|length_run((input : List[Word[8]]), (lens : List[Num]), sym, q) ==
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
    ),
    doc="The fields are the next cursor, repetition count and width. A zero count signals an invalid run.",
  )
  def_q(
    "read_run",
    q(
      (
        #|read_run(input, lens, token) == length_run(input, lens, FST(token), SND(token))
      ),
    ),
  )
  prim_q(
    "expand",
    q(
      (
        #|(expand : (Num, Num, List[Num], List[Word[8]], Num, List[Num]) -> (Num, List[Num]))(0, target,
        #|  tree, input, p, lens) ==
        #|  (if LENGTH(lens) == target { (p, lens) } else { (0, NIL) }) &&
        #|expand(SUC(n), target, tree, input, p, lens) ==
        #|  (if LENGTH(lens) == target { (p, lens) } else {
        #|    ((run : (Num, Num, Num)) =>
        #|      if FST(SND(run)) == 0 || target < LENGTH(lens) + FST(SND(run)) { (0, NIL) } else {
        #|        expand(n, target, tree, input, FST(run),
        #|          APPEND(lens, REPLICATE(FST(SND(run)), SND(SND(run)))))
        #|      })(read_run(input, lens, decode_symbol(input, p, tree, 7)))
        #|  })
      ),
    ),
    doc="Expand both alphabets together. A run may straddle their boundary. Every accepted symbol contributes at least one width.",
  )
  prim_q(
    "widths_take",
    q(
      (
        #|(widths_take : (Num, List[Num]) -> List[Num])(0, xs) == NIL &&
        #|  widths_take(SUC(n), xs) == CONS(HD(xs), widths_take(n, TL(xs)))
      ),
    ),
  )
  prim_q(
    "widths_drop",
    q(
      (
        #|(widths_drop : (Num, List[Num]) -> List[Num])(0, xs) == xs &&
        #|  widths_drop(SUC(n), xs) == widths_drop(n, TL(xs))
      ),
    ),
  )
  def_q(
    "dynamic_trees",
    q(
      (
        #|dynamic_trees(nll, expanded) ==
        #|  (if FST(expanded) == 0 { (0, NIL, NIL) } else {
        #|    (FST(expanded), widths_take(nll, SND(expanded)), widths_drop(nll, SND(expanded))) })
      ),
    ),
  )
  def_q(
    "expand_trees",
    q(
      (
        #|expand_trees(input, p, nll, nd, tree) ==
        #|  (if 286 < nll || 32 < nd || !valid_code_tree(tree) { (0, NIL, NIL) } else {
        #|    dynamic_trees(nll, expand(nll + nd, nll + nd, tree, input, p, NIL)) })
      ),
    ),
  )
  def_q(
    "dynamic_header",
    q(
      (
        #|dynamic_header(input, p, ncl) ==
        #|  (if in_bits(input, p, 14 + 3 * ncl) {
        #|    expand_trees(input, p + 14 + 3 * ncl, 257 + le_bits(input, p, 5),
        #|      1 + le_bits(input, p + 5, 5), cl_lengths(input, p + 14, ncl))
        #|  } else { (0, NIL, NIL) })
      ),
    ),
  )
}

///|
fn define_commands() -> Unit raise {
  lift_phase()
  lift_zState()
  lift_decodeResult()
  lift_stepResult()
  lift_cursor()
  lift_history()
  lift_zphase()
  lift_produced()
  lift_initial_state()
  lift_bad_command(
    doc="A command returns a final flag and a prospective state. Cursor zero can never advance a natural cursor and denotes rejection.",
  )
  prim_q(
    "stored_bytes",
    q(
      (
        #|(stored_bytes : (Num, List[Word[8]], Num, List[Word[8]]) -> List[Word[8]])(0, input, i,
        #|  hist) == hist &&
        #|stored_bytes(SUC(n), input, i, hist) ==
        #|  stored_bytes(n, input, i + 1, CONS(EL(i, input), hist))
      ),
    ),
  )
  def_q(
    "stored_command",
    q(
      (
        #|stored_command(input, q, hist, last, n) ==
        #|  (if in_bits(input, q, 32 + 8 * n) && n + le_bits(input, q + 16, 16) == 65535 {
        #|    (last, ZState(q + 32 + 8 * n, stored_bytes(n, input, DIV(q, 8) + 4, hist), Header))
        #|  } else { bad_command })
      ),
    ),
  )
  def_q(
    "dynamic_command",
    q(
      (
        #|dynamic_command(hist, last, trees) ==
        #|  (if FST(trees) == 0 { bad_command } else {
        #|    if valid_litlen_tree(FST(SND(trees))) && valid_distance_tree(SND(SND(trees))) {
        #|      (false, ZState(FST(trees), hist, Tokens(last, FST(SND(trees)), SND(SND(trees)))))
        #|    } else { bad_command } })
      ),
    ),
  )
  def_q(
    "block_command",
    q(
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
    ),
  )
  define_seed_copy()
  def_q(
    "match_command",
    q(
      (
        #|match_command(seed, window, hist, ph, q, n, d) ==
        #|  (if 1 <= d && d <= LENGTH(hist) + LENGTH(seed) && d <= window {
        #|    (false, ZState(q, seed_copy(n, d, hist, seed), ph))
        #|  } else { bad_command })
      ),
    ),
  )
  def_q(
    "distance_command",
    q(
      (
        #|distance_command(seed, window, input, hist, ph, n, tok) ==
        #|  (if SND(tok) == 0 || 30 <= FST(tok) { bad_command } else {
        #|    ((k : Num) => if in_bits(input, SND(tok), k) {
        #|      match_command(seed, window, hist, ph, SND(tok) + k, n,
        #|        EL(FST(tok), dist_base) + le_bits(input, SND(tok), k))
        #|    } else { bad_command })(EL(FST(tok), dist_extra)) })
      ),
    ),
  )
  def_q(
    "length_command",
    q(
      (
        #|length_command(seed, window, input, q, hist, ph, dlens, i) ==
        #|  ((k : Num) => if in_bits(input, q, k) {
        #|    distance_command(seed, window, input, hist, ph, EL(i, len_base) + le_bits(input, q, k),
        #|      decode_symbol(input, q + k, dlens, 15))
        #|  } else { bad_command })(EL(i, len_extra))
      ),
    ),
    doc="Entry 27 admits all five extra bits, including 31. Both 284 plus 31 and 285 encode a length of 258.",
  )
  def_q(
    "token_command",
    q(
      (
        #|token_command(seed, window, input, hist, last, ll, dlens, tok) ==
        #|  (if SND(tok) == 0 || 285 < FST(tok) { bad_command } else {
        #|   if FST(tok) < 256 {
        #|     (false, ZState(SND(tok), CONS(word(FST(tok)), hist), Tokens(last, ll, dlens)))
        #|   } else { if FST(tok) == 256 { (last, ZState(SND(tok), hist, Header)) } else {
        #|     length_command(seed, window, input, SND(tok), hist, Tokens(last, ll, dlens), dlens,
        #|       FST(tok) - 257)
        #|   } } })
      ),
    ),
  )
  prim_q(
    "phase_command",
    q(
      (
        #|phase_command(Header, (seed : List[Word[8]]), (window : Num), input, p, hist) ==
        #|  (if in_bits(input, p, 3) {
        #|    block_command(input, p + 3, hist, stream_bit(input, p) == 1, le_bits(input, p + 1, 2))
        #|  } else { bad_command }) &&
        #|phase_command(Tokens(last, ll, dlens), seed, window, input, p, hist) ==
        #|  token_command(seed, window, input, hist, last, ll, dlens, decode_symbol(input, p, ll, 15))
      ),
    ),
    on="phase",
  )
  def_q(
    "command",
    q(
      (
        #|command(window, input, s) ==
        #|  phase_command(zphase(s), NIL, window, input, cursor(s), history(s))
      ),
    ),
  )
}

///|
fn define_walk() -> Unit raise {
  lift_within_limit()
  lift_advances()
  lift_commit_command(
    doc="Validate one entire command before checking its resulting length. No partial command is committed. A zero-byte EOB at exact capacity still succeeds.",
  )
  def_q(
    "step",
    q(
      (
        #|step(limit, window, input, s) ==
        #|  ((cmd : (Bool, ZState)) =>
        #|  commit_command(limit, input, s, FST(cmd), SND(cmd)))(command(window, input, s))
      ),
    ),
  )
  lift_resume_walk()
  prim_q(
    "walk",
    q(
      (
        #|(walk : (Num, Option[Num], Num, List[Word[8]], ZState) -> DecodeResult)(0, limit, window,
        #|  input, s) == Exhausted &&
        #|walk(SUC(n), limit, window, input, s) ==
        #|  resume_walk(step(limit, window, input, s), (t : ZState) => walk(n, limit, window, input, t))
      ),
    ),
  )
  def_q(
    "inflate_raw",
    q(
      (
        #|inflate_raw(limit, window, (input : List[Word[8]]), p) ==
        #|  walk(1 + (8 * LENGTH(input) - p), limit, window, input, initial_state(p))
      ),
    ),
    doc="Raw DEFLATE returns the end bit position. RFC 1950 framing converts it to a consumed byte count after checking the trailer.",
  )
}

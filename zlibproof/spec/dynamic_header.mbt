// Describe the fields in emission order. Zero widths at omitted permutation
// positions have no representation in the bitstream.

///|
fn dynamic_header_rules() -> Unit raise {
  let l = @lists.thm
  let pair = [@pair.thm("FST"), @pair.thm("SND")]
  prim_q(
    "cl_slot",
    q(
      (
        #|(cl_slot : (List[Num], List[Word[8]], Num, Num, Num, Num) -> Bool)(NIL, input, p, n,
        #|  s, v) == (v == 0) &&
        #|  cl_slot(CONS(x, xs), input, p, n, s, v) ==
        #|  (if n ==
        #|  0 {v == 0} else {if x ==
        #|  s {fixed_field(input, p, 3, v)} else {cl_slot(xs, input, p + 3, n - 1, s, v)}})
      ),
    ),
    on="list",
  )
  let _ = lemma_q(
    "cl_slot_inverse",
    q(
      (
        #|∀ order : List[Num], ∀ input : List[Word[8]], ∀ p : Num, ∀ n : Num, ∀ s : Num,
        #|∀ v : Num,
        #|  cl_slot(order, input, p, n, s, v) →
        #|  cl_width(order, input, p, n, s) == v
      ),
    ),
    seq([
      @lists.list_induct_tac,
      gz_gen,
      rw([thm("cl_slot"), thm("cl_width"), thm("fixed_field")]),
      gz_split([thm("fixed_field")]),
      gz_strip,
      store_simp([]),
    ]),
  )
  def_q(
    "cl_fields",
    q(
      (
        #|cl_fields(input, p, n, (cl : List[Num])) ==
        #|  (LENGTH(cl) == 19 &&
        #|  (∀ i : Num, i < 19 → cl_slot(cl_order, input, p, n, i, EL(i, cl))))
      ),
    ),
  )
  let _ = lemma_q(
    "cl_lengths_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ n : Num, ∀ cl : List[Num],
        #|  cl_fields(input, p, n, cl) →
        #|  cl_lengths(input, p, n) == cl
      ),
    ),
    seq([
      rw([thm("cl_fields"), thm("cl_lengths")]),
      gz_strip,
      @simp.pure_once_rewrite_tac(ths([l("LIST_EQ")])),
      arw([l("LENGTH_LIST_OF_SEQ")]),
      gz_strip,
      store_simp([l("EL_LIST_OF_SEQ")]),
      @tactics.match_mp_tac(thm("cl_slot_inverse")),
      store_simp([]),
    ]),
    kind="theorem",
  )
  def_q(
    "run_fields",
    q(
      (
        #|run_fields(input, p, cl, (xs : List[Num]), q, r, x) ==
        #|  (∃ j : Num, dynamic_symbol(input, p, cl, j) &&
        #|  ((j < 16 && q == (p : Num) + EL((j : Num), (cl : List[Num])) && r == 1 &&
        #|  x == j) ||
        #|  (j == 16 && !(LENGTH(xs) == 0) &&
        #|  q == (p : Num) + EL((j : Num), (cl : List[Num])) + 2 && 3 <= r && r <= 6 &&
        #|  fixed_field(input, (p : Num) + EL((j : Num), (cl : List[Num])), 2, r - 3) &&
        #|  x == LAST(xs)) ||
        #|  (j == 17 && q == (p : Num) + EL((j : Num), (cl : List[Num])) + 3 && 3 <= r &&
        #|  r <= 10 &&
        #|  fixed_field(input, (p : Num) + EL((j : Num), (cl : List[Num])), 3, r - 3) &&
        #|  x == 0) ||
        #|  (j == 18 && q == (p : Num) + EL((j : Num), (cl : List[Num])) + 7 && 11 <= r &&
        #|  r <= 138 &&
        #|  fixed_field(input, (p : Num) + EL((j : Num), (cl : List[Num])), 7, r - 11) &&
        #|  x == 0)))
      ),
    ),
  )
  let _ = lemma_q(
    "run_fields_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ cl : List[Num], ∀ xs : List[Num], ∀ q : Num,
        #|∀ r : Num, ∀ x : Num,
        #|  valid_code_tree(cl) && run_fields(input, p, cl, xs, q, r, x) →
        #|  read_run(input, xs, decode_symbol(input, p, cl, 7)) == (q, r, x)
      ),
    ),
    seq([
      rw([thm("valid_code_tree"), thm("run_fields"), thm("fixed_field")]),
      gz_strip,
      fixed_fact(
        "dynamic_symbol_inverse",
        [q("cl"), q("j"), q("7"), q("input"), q("p")],
        arw([arith_q(q("1 <= 7"))]),
      ),
      @logic.subst_vars(),
      arw(pair + [thm("read_run"), thm("length_run")]),
      store_calc,
      arw([@pair.thm("PAIR_EQ")]),
      @tactics.try_tac(@int.asm_arith_tac),
    ]),
    kind="theorem",
  )
  prim_q(
    "run_stream",
    q(
      (
        #|(run_stream : (Num, List[Num], List[Word[8]], Num, List[Num], Num,
        #|  List[Num]) -> Bool)(0, cl, input, p, xs, q, ys) == (p == q && xs == ys) &&
        #|  run_stream(SUC(f), cl, input, p, xs, q, ys) ==
        #|  ((p == q && xs == ys) ||
        #|  (∃ k : Num, ∃ r : Num, ∃ x : Num, !(r == 0) && LENGTH(xs) + r <= LENGTH(ys) &&
        #|  run_fields(input, p, cl, xs, k, r, x) &&
        #|  run_stream(f, cl, input, k, APPEND(xs, REPLICATE(r, x)), q, ys)))
      ),
    ),
  )
  let _ = lemma_q(
    "expand_inverse",
    q(
      (
        #|∀ f : Num, ∀ cl : List[Num], ∀ input : List[Word[8]], ∀ p : Num, ∀ xs : List[Num],
        #|∀ q : Num, ∀ ys : List[Num],
        #|  valid_code_tree(cl) && run_stream(f, cl, input, p, xs, q, ys) →
        #|  expand(f, LENGTH(ys), cl, input, p, xs) == (q, ys)
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([thm("run_stream"), thm("expand")]),
      gz_strip,
      arw([]),
      fixed_fact(
        "run_fields_inverse",
        [q("input"), q("p"), q("cl"), q("xs"), q("k"), q("r"), q("x")],
        arw([]),
      ),
      have_q(
        q("!(LENGTH(xs) == LENGTH(ys)) && !(LENGTH(ys) < LENGTH(xs) + r)"),
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      arw(pair),
      store_simp([]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "widths_split",
    q(
      (
        #|∀ ll : List[Num], ∀ dl : List[Num],
        #|  widths_take(LENGTH(ll), APPEND(ll, dl)) == ll &&
        #|    widths_drop(LENGTH(ll), APPEND(ll, dl)) == dl
      ),
    ),
    seq([
      @lists.list_induct_tac,
      arw([
        l("LENGTH"),
        l("APPEND"),
        l("HD"),
        l("TL"),
        thm("widths_take"),
        thm("widths_drop"),
      ]),
    ]),
  )
  def_q(
    "dynamic_header_fields",
    q(
      (
        #|dynamic_header_fields(input, p, n, cl, (ll : List[Num]), (dl : List[Num]), q) ==
        #|  (257 <= LENGTH(ll) && LENGTH(ll) <= 286 && 1 <= LENGTH(dl) && LENGTH(dl) <= 30 &&
        #|  4 <= n && n <= 19 && valid_code_tree(cl) && in_bits(input, p, 14 + 3 * n) &&
        #|  fixed_field(input, p, 5, LENGTH(ll) - 257) &&
        #|  fixed_field(input, p + 5, 5, LENGTH(dl) - 1) &&
        #|  fixed_field(input, p + 10, 4, n - 4) && cl_fields(input, p + 14, n, cl) &&
        #|  !(q == 0) &&
        #|  run_stream(LENGTH(ll) + LENGTH(dl), cl, input, p + 14 + 3 * n, NIL, q,
        #|  APPEND(ll, dl)))
      ),
    ),
  )
  let _ = lemma_q(
    "dynamic_header_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ n : Num, ∀ cl : List[Num], ∀ ll : List[Num],
        #|∀ dl : List[Num], ∀ q : Num,
        #|  dynamic_header_fields(input, p, n, cl, ll, dl, q) →
        #|  dynamic_header(input, p, 4 + le_bits(input, p + 10, 4)) == (q, ll, dl)
      ),
    ),
    seq([
      rw([thm("dynamic_header_fields"), thm("fixed_field")]),
      gz_strip,
      fixed_fact(
        "cl_lengths_inverse",
        [q("input"), q("p + 14"), q("n"), q("cl")],
        arw([]),
      ),
      fixed_fact(
        "expand_inverse",
        [
          q("LENGTH(ll) + LENGTH(dl)"),
          q("cl"),
          q("input"),
          q("p + 14 + 3 * n"),
          q("(NIL : List[Num])"),
          q("q"),
          q("APPEND(ll, dl)"),
        ],
        arw([]),
      ),
      have_q(
        q(
          (
            #|257 + (LENGTH(ll) - 257) == LENGTH(ll) && 1 + (LENGTH(dl) - 1) == LENGTH(dl) &&
            #|  4 + (n - 4) == n && !(286 < LENGTH(ll)) && !(32 < LENGTH(dl))
          ),
        ),
        @int.asm_arith_tac,
      ),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([l("LENGTH_APPEND")]))),
      @logic.split_conjs(),
      arw(
        pair +
        ["dynamic_header", "expand_trees", "dynamic_trees", "widths_split"].map(
          thm,
        ),
      ),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "dynamic_command_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ n : Num, ∀ cl : List[Num], ∀ ll : List[Num],
        #|∀ dl : List[Num], ∀ q : Num, ∀ last : Bool, ∀ h : List[Word[8]],
        #|  dynamic_header_fields(input, p, n, cl, ll, dl, q) && valid_litlen_tree(ll) &&
        #|    valid_distance_tree(dl) →
        #|  dynamic_command(h, last,
        #|    dynamic_header(input, p, 4 + le_bits(input, p + 10, 4))) ==
        #|    (false, ZState(q, h, Tokens(last, ll, dl)))
      ),
    ),
    seq([
      gz_strip,
      fixed_fact(
        "dynamic_header_inverse",
        [q("input"), q("p"), q("n"), q("cl"), q("ll"), q("dl"), q("q")],
        arw([]),
      ),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(ths([thm("dynamic_header_fields")])),
      ),
      @logic.split_conjs(),
      arw(pair + [thm("dynamic_command")]),
    ]),
    kind="theorem",
  )
}

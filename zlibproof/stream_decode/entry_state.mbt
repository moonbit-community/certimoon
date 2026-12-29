// Both the reset and the optional dictionary copy are confined to the
// decoder's 40960-byte prefix. State may be larger than the ABI minimum.

///|
fn sd_entry_state() -> Unit raise {
  let s = sd_state
  let seed = "(seed : \{bs})"
  let tail = "(tail : \{bs})"
  let a = "(a : Num)"
  let n = "(n : Num)"
  let i = "(i : Num)"
  let xs = sd_xs
  let ys = sd_bulk_ys
  let patch = "APPEND(take(\{a},\{xs}),APPEND(\{ys},drop(\{n},drop(\{a},\{xs}))))"
  let _ = lemma(
    "sd_patch_suffix",
    "∀ xs : \{bs}, ∀ a : Num, ∀ n : Num, ∀ ys : \{bs}, ∀ k : Num, " +
    "a+n <= k && k <= LENGTH(xs) && LENGTH(ys) == n → drop(k,\{patch}) == drop(k,xs)",
    seq([
      strip,
      sd_fact(
        "sd_patch_length",
        [xs, a, n, ys],
        seq([arw([]), @int.asm_arith_tac]),
      ),
      @simp.pure_once_rewrite_tac(ths([@lists.thm("LIST_EQ")])),
      arw([thm("length_drop")]),
      @tactics.x_gen_tac(tm(i)),
      @tactics.disch_tac,
      @logic.have(
        "(k : Num)+\{i} < LENGTH(\{xs}) && k+i < LENGTH(\{patch})",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([thm("el_drop")])),
      @tactics.match_mp_tac(thm("sd_patch_other")),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  let eof = word("eof")
  let init = "APPEND(sd_initial,\{tail})"
  let scratch = "sd_seed_scratch(\{tail},\{seed})"
  let fresh = "sd_seed_view(\{scratch},\{seed},\{eof})"
  let size = "ring_len(LENGTH(\{seed}))"
  let src = "drop(LENGTH(\{seed})-\{size},\{seed})"
  let pos = "ring_start(\{seed})"
  let writes = [
    (56, word("word(\{size})")),
    (60, word("word(\{pos})")),
    (20, eof),
    (12, word("word(2)")),
  ]
  let suffix = (initial : String, stores : Array[(Int32, String)]) => {
    let mut buf = initial
    let tactics = []
    for (offset, value) in stores {
      let args = [buf, offset.to_string(), value]
      tactics.push(sd_fact("sd_write_view", args, @int.asm_arith_tac))
      tactics.push(
        sd_fact("sd_write_suffix", args + ["40960"], @int.asm_arith_tac),
      )
      buf = "sd_write(\{buf},\{offset},\{value})"
    }
    seq(tactics)
  }
  let fresh_args = [tail, seed, eof]
  let _ = lemma(
    "sd_seed_suffix",
    "∀ tail : \{bs}, ∀ seed : \{bs}, ∀ eof : Word[32], 40704 <= LENGTH(tail) → drop(40960,\{fresh}) == drop(40960,\{init})",
    seq([
      strip,
      @tactics.mp_tac(at("sd_seed_length", [seed])),
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact(
        "sd_patch_suffix",
        [tail, "7936", size, src, "40704"],
        seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      sd_fact("sd_seed_scratch_view", [tail, seed], arw([])),
      @logic.have(
        "LENGTH(APPEND(sd_initial,\{scratch})) == 256+LENGTH(\{tail})",
        arw([@lists.thm("LENGTH_APPEND"), thm("sd_initial_length")]),
      ),
      suffix("APPEND(sd_initial,\{scratch})", writes),
      @tactics.mp_tac(at("sd_slice_skip", ["sd_initial", tail, "40704"])),
      @tactics.mp_tac(at("sd_slice_skip", ["sd_initial", scratch, "40704"])),
      arw([
        thm("sd_initial_length"),
        thm("sd_seed_view"),
        arith("256+40704 == 40960"),
      ]),
      strip,
      arw([thm("sd_seed_scratch")]),
    ]),
  )
  let v = "(v : StreamDecState)"
  let view = "(view : \{bs})"
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let head = "sd_started(\{s},\{v},\{view},\{eof})"
  def(
    "sd_started",
    "\{head} == (sd_running(view) && LENGTH(view) == LENGTH(state) && drop(40960,view) == drop(40960,state) && " +
    "sd_at(view,20) == val(eof) && sd_at(view,40) == sd_at(state,40) && sd_frame_same(state,view) && " +
    "(∃ seed : \{bs}, ∃ c : \{bs}, ∃ out : \{bs}, sd_account(view,v,NIL,NIL,v,seed,c,out)))",
  )
  let resumed = "sd_write(\{sd_cleared(s)},20,\{eof})"
  let zero = word("word(0)")
  let _ = lemma(
    "sd_started_resume",
    "∀ state : \{bs}, ∀ v : StreamDecState, ∀ eof : Word[32], sd_running_rep(state,v) && val(eof) <= 1 → " +
    "sd_started(state,v,sd_write(\{resumed},12,word(sd_at(state,12))),eof)",
    seq([
      rw([thm("sd_running_rep")]),
      strip,
      sd_fact("sd_running_resume", [s, eof], arw([])),
      suffix(s, [(0, zero), (4, zero), (20, eof)]),
      seq(
        [8, 24, 28, 36, 44].map(k => {
          let ks = k.to_string()
          seq([
            sd_fact("sd_write_other32", [s, "0", zero, ks], @int.asm_arith_tac),
            sd_fact(
              "sd_write_other32",
              ["sd_write(\{s},0,\{zero})", "4", zero, ks],
              @int.asm_arith_tac,
            ),
            sd_fact(
              "sd_write_other32",
              [sd_cleared(s), "20", eof, ks],
              @int.asm_arith_tac,
            ),
          ])
        }),
      ),
      arw([thm("sd_started"), thm("sd_frame_same")]),
      sd_witness([seed, c, out]),
      @tactics.match_mp_tac(at("sd_account_resume", [s, v, seed, c, out, eof])),
      arw([]),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "sd_started_fresh",
    "∀ tail : \{bs}, ∀ seed : \{bs}, ∀ eof : Word[32], 40704 <= LENGTH(tail) && val(eof) <= 1 → " +
    "sd_started(\{init},dec_start(seed),\{fresh},eof)",
    seq([
      strip,
      sd_fact("sd_seeded_start", fresh_args, arw([])),
      sd_fact("sd_seed_suffix", fresh_args, arw([])),
      sd_fact("sd_seed_scratch_view", [tail, seed], arw([])),
      sd_fact("sd_running_seed", [scratch, seed, eof], arw([])),
      arw([thm("sd_started"), thm("sd_frame_same"), thm("sd_initial_cells")]),
      sd_witness([seed, "(NIL : \{bs})", "(NIL : \{bs})"]),
      @tactics.match_mp_tac(thm("sd_account_start")),
      arw([]),
    ]),
    kind="theorem",
  )
}

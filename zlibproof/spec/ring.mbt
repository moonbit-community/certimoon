// Ring addresses are physical byte indices. The logical history used by
// copy and seed_copy is newest first and may be arbitrarily long.

///|
let ring_ty = "(Num) -> Word[8]"

///|
fn ring_rules() -> Unit raise {
  let l = @lists.thm
  let r = "(r : \{ring_ty})"
  let p = "(p : Num)"
  let h = "(h : \{bs})"
  let x = "(x : Word[8])"
  let i = "(i : Num)"
  let rp = "∀ r : \{ring_ty}, ∀ p : Num, "
  let vars = rp + "∀ h : \{bs}, "
  def("ring_len", "ring_len((n : Num)) == (if n < 32768 { n } else { 32768 })")
  def("ring_next", "ring_next(\{p}) == (if p == 32767 { 0 } else { SUC(p) })")
  def(
    "ring_slot",
    "ring_slot(\{p},\{i}) == (if i < p { p-SUC(i) } else { p+32768-SUC(i) })",
  )
  def("ring_read", "ring_read(\{r},p,d) == r(ring_slot(p,d-1))")
  def(
    "ring_history",
    "ring_history(\{r},p,n) == list_of_seq((j : Num) => r(ring_slot(p,j)),n)",
  )
  def(
    "ring_push",
    "ring_push(\{r},\{p},\{x}) == ((j : Num) => if j == p { x } else { r(j) })",
  )
  def(
    "ring_tracks",
    "ring_tracks(\{r},\{p},\{h}) == (p < 32768 && " +
    "(∀ j : Num, j < LENGTH(h) && j < 32768 → r(ring_slot(p,j)) == EL(j,h)))",
  )
  let _ = lemma(
    "ring_slot_range",
    "∀ p : Num, ∀ i : Num, p < 32768 && i < 32768 → " +
    "ring_slot(p,i) < 32768 && ring_slot(p,i) == MOD(p+32768-SUC(i),32768)",
    seq([
      gz_strip,
      rw([thm("ring_slot")]),
      @class.cond_cases_tac,
      @tactics.first(
        @list.List([
          @logic.solve(@int.asm_arith_tac),
          seq([
            @tactics.conv_tac(@equal.sym_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_UNIQ")),
            @tactics.first(
              @list.List(
                ["0", "1"].map(q => {
                  @logic.solve(
                    seq([@tactics.exists_tac(tm(q)), @int.asm_arith_tac]),
                  )
                }),
              ),
            ),
          ]),
        ]),
      ),
    ]),
  )
  let shift = [thm("ring_slot"), thm("ring_next")]
  let _ = lemma(
    "ring_newest",
    "∀ p : Num, p < 32768 → ring_next(p) < 32768 && ring_slot(ring_next(p),0) == p",
    seq([
      gz_gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      rw(shift),
      gz_split([]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "ring_older",
    "∀ p : Num, ∀ i : Num, p < 32768 && SUC(i) < 32768 → " +
    "ring_slot(ring_next(p),SUC(i)) == ring_slot(p,i) && !(ring_slot(p,i) == p)",
    seq([
      gz_gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      rw(shift),
      gz_split([]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "ring_read_history",
    vars +
    "∀ d : Num, ring_tracks(r,p,h) && 1 <= d && d <= LENGTH(h) && d <= 32768 → " +
    "ring_read(r,p,d) == EL(d-1,h)",
    seq([
      rw([thm("ring_tracks"), thm("ring_read")]),
      gz_strip,
      @tactics.first_assum(@tactics.match_mp_tac),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "ring_history_exact",
    vars +
    "ring_tracks(r,p,h) → " +
    "ring_history(r,p,ring_len(LENGTH(h))) == take(ring_len(LENGTH(h)),h)",
    seq([
      rw([thm("ring_tracks"), thm("ring_history")]),
      gz_strip,
      have(
        "ring_len(LENGTH(\{h})) <= LENGTH(h) && ring_len(LENGTH(h)) <= 32768",
        seq([rw([thm("ring_len")]), @class.cond_cases_tac, @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      @simp.pure_once_rewrite_tac(ths([l("LIST_EQ")])),
      store_simp([l("LENGTH_LIST_OF_SEQ"), thm("length_take")]),
      gz_strip,
      store_simp([l("EL_LIST_OF_SEQ"), thm("el_take")]),
      @tactics.first_assum(@tactics.match_mp_tac),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "ring_push_tracks",
    vars +
    "∀ x : Word[8], ring_tracks(r,p,h) → " +
    "ring_tracks(ring_push(r,p,x),ring_next(p),CONS(x,h))",
    seq([
      rw([thm("ring_tracks")]),
      gz_gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      fixed_fact("ring_newest", [p], arw([])),
      arw([]),
      @tactics.x_gen_tac(tm(i)),
      @tactics.struct_cases_tac(@bool.spec(tm(i), @nums.thm("num_CASES"))),
      arw([thm("ring_push"), l("EL"), l("HD"), l("TL"), l("LENGTH")]),
      gz_strip,
      fixed_fact("ring_older", [p, "(n : Num)"], arw([])),
      arw([]),
      @tactics.first_assum(@tactics.match_mp_tac),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
}

///|
fn ring_copy_rules() -> Unit raise {
  let l = @lists.thm
  let r = "(r : \{ring_ty})"
  let p = "(p : Num)"
  let d = "(d : Num)"
  let seed = "(seed : \{bs})"
  let h = "(h : \{bs})"
  let read = "ring_read(\{r},\{p},\{d})"
  let push = "ring_push(\{r},\{p},\{read})"
  let n = "ring_len(LENGTH(\{seed}))"
  def(
    "ring_start",
    "ring_start(\{seed}) == (if LENGTH(seed) < 32768 { LENGTH(seed) } else { 0 })",
  )
  def(
    "ring_load_dict",
    "ring_load_dict(\{r},\{seed}) == ((i : Num) => if i < \{n} { EL(LENGTH(seed)-\{n}+i,seed) } else { r(i) })",
  )
  let _ = lemma(
    "ring_seed_slot",
    "∀ seed : \{bs}, ∀ j : Num, j < LENGTH(seed) && j < 32768 → " +
    "ring_slot(ring_start(seed),j) < ring_len(LENGTH(seed)) && " +
    "LENGTH(seed)-ring_len(LENGTH(seed))+ring_slot(ring_start(seed),j) == LENGTH(seed)-SUC(j)",
    seq([
      gz_strip,
      rw(["ring_len", "ring_slot", "ring_start"].map(thm)),
      gz_split([]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "ring_dictionary",
    "∀ r : \{ring_ty}, ∀ seed : \{bs}, " +
    "ring_tracks(ring_load_dict(r,seed),ring_start(seed),REVERSE(seed))",
    seq([
      rw([thm("ring_tracks"), l("LENGTH_REVERSE")]),
      gz_strip,
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              rw([thm("ring_start")]),
              @class.cond_cases_tac,
              @int.asm_arith_tac,
            ]),
          ),
          seq([
            fixed_fact("ring_seed_slot", [seed, "(j : Num)"], arw([])),
            @tactics.mp_tac(
              at("history_forward", ["REVERSE(\{seed})", "(j : Num)"]),
            ),
            arw([
              thm("ring_load_dict"),
              l("REVERSE_REVERSE"),
              l("LENGTH_REVERSE"),
            ]),
            gz_strip,
            arw([]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let hist = "APPEND(\{h},REVERSE(\{seed}))"
  let vars = "∀ n : Num, ∀ d : Num, ∀ h : \{bs}, ∀ seed : \{bs}, "
  def("copy_one", "copy_one(\{d},\{h},\{seed}) == CONS(EL(d-1,\{hist}),h)")
  let recs = [thm("copy"), thm("seed_copy"), l("APPEND"), thm("copy_one")]
  let _ = lemma(
    "seed_copy_step",
    vars +
    "seed_copy(0,d,h,seed) == h && seed_copy(SUC(n),d,h,seed) == seed_copy(n,d,copy_one(d,h,seed),seed)",
    rw(recs + [l("REVERSE_APPEND"), l("REVERSE_REVERSE"), thm("unseed_append")]),
  )
  let pack = "(\{ring_ty},Num,\{bs})"
  prim(
    "ring_copy_match",
    "(ring_copy_match : (Num,Num,\{ring_ty},Num,\{bs}) -> \{pack})(0,d,r,p,h) == (r,p,h) && " +
    "ring_copy_match(SUC(n),d,r,p,h) == ring_copy_match(n,d,\{push},ring_next(p),CONS(\{read},h))",
  )
  let res = "ring_copy_match(n,d,r,p,h)"
  let post = "SND(SND(\{res})) == seed_copy(n,d,h,seed) && " +
    "ring_tracks(FST(\{res}),FST(SND(\{res})),APPEND(seed_copy(n,d,h,seed),REVERSE(seed)))"
  let tracks = "ring_tracks(r,p,\{hist})"
  let _ = lemma(
    "ring_copy_seeded",
    vars +
    "∀ r : \{ring_ty}, ∀ p : Num, " +
    "\{tracks} && 1 <= d && d <= 32768 && d <= LENGTH(h)+LENGTH(seed) → \{post}",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          rw([
            thm("ring_copy_match"),
            thm("seed_copy_step"),
            @pair.thm("FST"),
            @pair.thm("SND"),
          ]),
          gz_strip,
          arw([]),
        ]),
        seq([
          gz_gen,
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          fixed_fact(
            "ring_read_history",
            [r, p, hist, d],
            arw([l("LENGTH_APPEND"), l("LENGTH_REVERSE")]),
          ),
          fixed_fact("ring_push_tracks", [r, p, hist, read], arw([])),
          @tactics.first_assum(t => {
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List(
                  [d, "CONS(\{read},\{h})", seed, push, "ring_next(\{p})"].map(
                    tm,
                  ),
                ),
                t,
              ),
            )
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              seq([
                rw([l("LENGTH"), l("APPEND")]),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.first(
                  @list.List([
                    @tactics.first_assum(t => @tactics.accept_tac(t)),
                    @int.asm_arith_tac,
                  ]),
                ),
              ]),
              seq([
                arw([
                  thm("ring_copy_match"),
                  thm("seed_copy_step"),
                  thm("copy_one"),
                ]),
                gz_strip,
                arw([]),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
    kind="theorem",
    doc="Each iteration observes the preceding writes. This includes overlap, wraparound and matches that cross the dictionary boundary.",
  )
}

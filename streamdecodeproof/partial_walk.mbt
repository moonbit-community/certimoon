// When a command is incomplete the walk starts at the original command
// boundary. Any successful completion must consume the input prefix and
// preserve every byte the streaming decoder has already delivered.

///|
fn sd_partial_walk() -> Unit raise {
  let s = "(s : ZState)"
  let seed = "(seed : \{bs})"
  let win = "(win : Num)"
  let input = "(input : \{bs})"
  let u = "SND(seed_command(\{seed},\{win},\{input},\{s}))"
  let neq = @ind_types.distinctness("decodeResult")
  let simp = [
    neq,
    @equal.gsym(neq),
    @ind_types.injectivity("decodeResult"),
    thm("resume_walk"),
  ]
  let _ = lemma(
    "sd_walk_first",
    "∀ n : Num, ∀ seed : \{bs}, ∀ limit : Option[Num], ∀ win : Num, ∀ input : \{bs}, ∀ s : ZState, ∀ ys : \{bs}, ∀ k : Num, " +
    "seed_walk(SUC(n),seed,limit,win,input,s) == Ok(ys,k) → " +
    "advances(input,s,\{u}) && cursor(\{u}) <= k && sd_preserves(history(\{u}),REVERSE(ys))",
    seq([
      gen,
      rw([thm("seed_walk"), thm("seed_step"), thm("commit_command")]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(simp)])),
      @tactics.disch_then(h => {
        @tactics.first(
          @list.List([
            @logic.solve(
              seq([
                @tactics.strip_assume_tac(h),
                @logic.subst_vars(),
                arw([
                  @lists.thm("REVERSE_REVERSE"),
                  thm("sd_preserves_refl"),
                  @arith.thm("LE_REFL"),
                ]),
              ]),
            ),
            g => {
              seq([
                @tactics.strip_assume_tac(
                  @drule.match_mp(thm("sd_seed_success"))(h),
                ),
                arw([]),
                @int.asm_arith_tac,
              ])(g)
            },
          ]),
        )
      }),
    ]),
  )
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let h = "(h : \{bs})"
  let p = "(p : Num)"
  let ph = "(phase : Phase)"
  let z = "(z : \{bs})"
  let cap = "(cap : Num)"
  let buf = "APPEND(\{c},\{z})"
  let old = "ZState(\{p},REVERSE(\{h}),\{ph})"
  let next = "SND(seed_command(\{seed},\{win},\{buf},\{old}))"
  let limit = "SOME(LENGTH(\{out})+\{cap})"
  let n = "8*LENGTH(\{buf})-\{p}"
  let walk = "seed_walk(SUC(\{n}),\{seed},\{limit},\{win},\{buf},\{old})"
  let vars = "∀ seed : \{bs}, ∀ win : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ h : \{bs}, ∀ p : Num, ∀ phase : Phase, "
  let keeps = "advances(\{buf},\{old},\{next}) → 8*LENGTH(c) <= cursor(\{next})+7 && sd_preserves(REVERSE(out),history(\{next}))"
  let _ = lemma(
    "sd_walk_in_progress",
    vars +
    "∀ z : \{bs}, ∀ cap : Num, (\{keeps}) → dec_can_split(sd_walk(seed,win,c,out,h,p,phase,z,cap),c,out)",
    seq([
      gen,
      @tactics.disch_tac,
      rw([thm("sd_walk"), arith("∀ n : Num, 1+n == SUC(n)")]),
      @tactics.mp_tac(at("sd_split_success", [c, "REVERSE(\{out})", walk])),
      rw([@lists.thm("REVERSE_REVERSE")]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            gen,
            @tactics.disch_then(h => {
              @tactics.strip_assume_tac(
                @drule.match_mp(thm("sd_walk_first"))(h),
              )
            }),
            @tactics.first_assum(t => {
              @tactics.first_assum(u => {
                @tactics.strip_assume_tac(@bool.mp(t, u))
              })
            }),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @int.asm_arith_tac,
                seq([
                  @tactics.match_mp_tac(
                    at("sd_preserves_trans", [
                      "REVERSE(\{out})",
                      "history(\{next})",
                      "REVERSE((out' : \{bs}))",
                    ]),
                  ),
                  arw([]),
                ]),
              ]),
            ),
          ]),
          rw([]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let v = "(v : StreamDecState)"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let q = "(q : Num)"
  let width = "(width : Num)"
  let cs = "APPEND(\{c},\{x})"
  let os = "APPEND(\{out},\{y})"
  let t = "sd_checkpoint(\{v},\{c},\{out},\{x},\{y},\{q},\{width})"
  let enough = keeps
    .replace_all(old=c, new=cs)
    .replace_all(old="LENGTH(c)", new="LENGTH(\{cs})")
    .replace_all(old="REVERSE(out)", new="REVERSE(\{os})")
  let boundary = "sd_boundary(v,seed,win,c,out,h,p,phase)"
  let _ = lemma(
    "sd_partial_checkpoint",
    vars +
    "∀ v : StreamDecState, ∀ x : \{bs}, ∀ y : \{bs}, ∀ q : Num, ∀ width : Num, " +
    "\{boundary} && p <= q && (∀ z : \{bs}, \{enough}) → " +
    "dec_demand(v,x,y) && sd_boundary(\{t},seed,win,\{cs},\{os},h,p,phase)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "LENGTH(\{h}) <= 258*\{p}",
        seq([
          @tactics.undisch_tac(
            tm("sd_boundary(\{v},\{seed},\{win},\{c},\{out},\{h},\{p},\{ph})"),
          ),
          rw([thm("sd_boundary")]),
          strip,
          arw([]),
        ]),
      ),
      rw([thm("sd_checkpoint")]),
      @tactics.match_mp_tac(
        at("sd_boundary_extend", [
          seed,
          win,
          c,
          out,
          h,
          p,
          ph,
          v,
          x,
          y,
          q,
          "le_bits(\{cs},\{q},\{width})",
          width,
          "2064*LENGTH(\{cs})-LENGTH(\{os})",
          h,
          p,
          ph,
        ]),
      ),
      arw([]),
      gen,
      @tactics.match_mp_tac(
        at("sd_walk_in_progress", [seed, win, cs, os, h, p, ph, z, cap]),
      ),
      @tactics.first_assum(t => @tactics.match_accept_tac(t)),
    ]),
    kind="theorem",
  )
}

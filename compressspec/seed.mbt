// The seed is the dictionary suffix in forward order. States carry only O,
// newest first. A command sees S ++ O and can overlap the seed boundary.
// Project back to O before progress, capacity and final-output checks.

///|
fn define_seeded() -> Unit raise {
  prim(
    "unseed",
    "unseed((NIL : \{bs}), (xs : \{bs})) == xs && unseed(CONS(x,seed),xs) == unseed(seed,TL(xs))",
    on="list",
  )
  let _ = lemma(
    "unseed_append",
    "∀ seed : \{bs}, ∀ out : \{bs}, unseed(seed,APPEND(seed,out)) == out",
    seq([
      @lists.list_induct_tac,
      arw([thm("unseed"), @lists.thm("APPEND"), @lists.thm("TL")]),
    ]),
  )
  prim(
    "output_state",
    "output_state(ZState(p,hist,ph),seed) == ZState(p,REVERSE(unseed(seed,REVERSE(hist))),ph)",
    on="zState",
  )
  def(
    "seed_command",
    "seed_command(seed,window,input,s) == phase_command(zphase(s),window,input,cursor(s),APPEND(history(s),REVERSE(seed)))",
  )
  def(
    "seed_step",
    (
      #|seed_step(seed,limit,window,input,s) ==
      #|  ((cmd : (Bool,ZState)) => commit_command(limit,input,s,FST(cmd),output_state(SND(cmd),seed)))
      #|    (seed_command(seed,window,input,s))
    ),
  )
  prim(
    "seed_walk",
    (
      $|(seed_walk : (Num, \{bs}, Option[Num], Num, \{bs}, ZState) -> DecodeResult)(0,seed,limit,window,input,s) == Exhausted &&
      #|seed_walk(SUC(n),seed,limit,window,input,s) ==
      #|  resume_walk(seed_step(seed,limit,window,input,s),
      #|    (t : ZState) => seed_walk(n,seed,limit,window,input,t))
    ),
  )
  def(
    "inflate_raw_seeded",
    "inflate_raw_seeded(seed,limit,window,input,p) == seed_walk(1+(8*LENGTH(input)-p),seed,limit,window,input,initial_state(p))",
    doc="The seed supplies history only. The capacity and successful result count newly produced bytes.",
  )
  let empty = lemma(
    "output_state_empty",
    "∀ s : ZState, output_state(s,NIL) == s",
    seq([
      @tactics.gen_tac,
      @tactics.struct_cases_tac(
        @bool.spec(tm("(s : ZState)"), @ind_types.cases("zState")),
      ),
      rw([thm("output_state"), thm("unseed"), @lists.thm("REVERSE_REVERSE")]),
    ]),
  )
  let step = lemma(
    "seed_step_empty",
    state_args + "seed_step(NIL,limit,window,input,s) == step(limit,window,input,s)",
    rw(["seed_step", "seed_command", "step", "command"].map(thm) +
      [empty, @lists.thm("REVERSE"), @lists.thm("APPEND_NIL")]),
  )
  let walk = lemma(
    "seed_walk_empty",
    "∀ n : Num, " + state_args +
    "seed_walk(n,NIL,limit,window,input,s) == walk(n,limit,window,input,s)",
    seq([@nums.induct_tac, arw([thm("seed_walk"), thm("walk"), step])]),
  )
  let raw = lemma(
    "inflate_raw_seeded_empty",
    "∀ limit : Option[Num], ∀ window : Num, ∀ input : \{bs}, ∀ p : Num, inflate_raw_seeded(NIL,limit,window,input,p) == inflate_raw(limit,window,input,p)",
    rw([thm("inflate_raw_seeded"), thm("inflate_raw"), walk]),
    kind="theorem",
  )
  def(
    "spec_decode_into_seeded",
    (
      #|spec_decode_into_seeded(seed,input,cap) ==
      #|  (if !zheader_valid(input) { Invalid } else {
      #|    if has_dictionary(input) { UnsupportedDictionary } else {
      #|      finish_member(inflate_raw_seeded(seed,SOME(cap),zwindow(input),input,16),input) } })
    ),
    doc="Apply the legacy RFC 1950 framing policy to a supplied history suffix. FDICT retains its legacy error.",
  )
  let _ = lemma(
    "spec_decode_into_seeded_empty",
    "∀ input : \{bs}, ∀ cap : Num, spec_decode_into_seeded(NIL,input,cap) == spec_decode_into(input,cap)",
    rw([thm("spec_decode_into_seeded"), thm("spec_decode_into"), thm("decode"), raw]),
    kind="theorem",
  )
}

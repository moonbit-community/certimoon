// Track the committed output prefix through every command, including errors.

///|
fn define_member() -> Unit raise {
  def("zlen", "zlen(input,i) == zbyte(input,i)+256*zbyte(input,i+1)")
  def("zcompl", "zcompl(input,i) == zbyte(input,i+2)+256*zbyte(input,i+3)")
  @logic.datatype("memberResult", [("MemberResultOf", ["Num", "Num", bs])])
  for
    (name, term) in [
      ("zkind", "code"),
      ("zpos", "i"),
      ("zout", "REVERSE(hist)"),
    ] {
    prim(
      name,
      "\{name}(MemberResultOf(code,i,hist)) == \{term}",
      on="memberResult",
    )
  }
  def("zend", "zend(i,hist) == MemberResultOf(0,i,hist)")
  def(
    "zcommit",
    (
      #|zcommit(input,cap,s,run,(cmd : (Bool,ZState))) ==
      #| (if !advances(input,s,SND(cmd)) { MemberResultOf(1,0,history(s)) } else {
      #|  if !(produced(SND(cmd)) <= cap) { MemberResultOf(2,0,history(s)) } else {
      #|  if FST(cmd) { zend(DIV(cursor(SND(cmd))+7,8),history(SND(cmd))) }
      #|  else { run(SND(cmd)) } } })
    ),
  )
  prim(
    "zscan",
    (
      #|zscan(0,seed,win,input,cap,s) == MemberResultOf(6,0,history(s)) &&
      #|zscan(SUC(fuel),seed,win,input,cap,s) ==
      #| zcommit(input,cap,s,(t : ZState) => zscan(fuel,seed,win,input,cap,t),seed_command(seed,win,input,s))
    ),
  )
  def(
    "zraw",
    (
      #|zraw(input,cap,size,win,origin,seed) ==
      #| (if size < 4096 { MemberResultOf(4,0,NIL) } else {
      #|    zscan(SUC(8*LENGTH(input)-8*origin),seed,win,input,cap,initial_state(8*origin)) })
    ),
    doc="The origin and successful cursor are absolute byte offsets in the supplied source.",
  )
  def(
    "raw_observe", "raw_observe(res) == (if zkind(res) == 0 { Ok(zout(res),zpos(res)) } else if zkind(res) == 2 { OutputFull } else { Invalid })",
  )
  let _ = lemma(
    "stored_length",
    "∀ n : Num, " +
    input_vars +
    "∀ hist : \{bs}, " +
    "LENGTH(stored_bytes(n,input,i,hist)) == LENGTH(hist)+n",
    seq([
      @nums.induct_tac,
      arw([thm("stored_bytes"), @lists.thm("LENGTH")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "zlen_bounds",
    input_vars + "zlen(input,i) < 65536 && zcompl(input,i) < 65536",
    seq(
      [gen(), rw([thm("zlen"), thm("zcompl")])] +
      [0, 1, 2, 3].map(k => {
        @tactics.mp_tac(
          at("zbyte_bound", [
            "(input : \{bs})",
            if k == 0 {
              "(i : Num)"
            } else {
              "(i : Num)+\{k}"
            },
          ]),
        )
      }) +
      [@int.arith_tac],
    ),
  )
}

///|
fn prove_member_refinement() -> Unit raise {
  let scan = "zscan(n,seed,win,input,cap,s)"
  let obs = [
    "zkind", "raw_observe", "zout", "zpos", "resume_walk", "finish_flate", "zend",
  ].map(thm)
  let simp = seq([arw(obs), calc(), arw([])])
  let _ = lemma(
    "zscan_refines_walk",
    "∀ n : Num, ∀ seed : \{bs}, ∀ win : Num, ∀ input : \{bs}, ∀ cap : Num, ∀ s : ZState, raw_observe(\{scan}) == finish_flate(seed_walk(n,seed,SOME(cap),win,input,s))",
    seq([
      @nums.induct_tac,
      gen(),
      rw([thm("zscan"), thm("seed_walk")]),
      @tactics.try_tac(solve(simp)),
      rw(["seed_step", "commit_command", "within_limit", "zcommit"].map(thm)),
      @tactics.repeat_tac(
        seq([
          @class.cond_cases_tac,
          rw([thm("resume_walk"), thm("finish_flate")]),
        ]),
      ),
      @tactics.first(
        @list.List([
          solve(@tactics.first_assum(t => @tactics.match_accept_tac(t))),
          simp,
        ]),
      ),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "zraw_refines_spec",
    "∀ input : \{bs}, ∀ cap : Num, ∀ size : Num, ∀ seed : \{bs}, ∀ win : Num, ∀ origin : Num, 4096 <= size → raw_observe(zraw(input,cap,size,win,origin,seed)) == finish_flate(inflate_raw_seeded(seed,SOME(cap),win,input,8*origin))",
    seq([
      strip(),
      have("!((size : Num) < 4096)", @int.asm_arith_tac),
      arw([
        thm("zraw"),
        thm("inflate_raw_seeded"),
        thm("zscan_refines_walk"),
        arith("∀ x : Num, 1+x == SUC(x)"),
      ]),
    ]),
    kind="theorem",
  )
}

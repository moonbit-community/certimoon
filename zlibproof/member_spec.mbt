// Extend walk with the committed prefix on error, and distinguish reaching
// a dynamic header (tag 5) from ordinary Invalid. The command, validity
// checks and fuel parameter remain those of the bit-level specification.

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
  def(
    "ztrailer",
    "ztrailer((input : \{bs}),i,hist) == (if i+4 <= LENGTH(input) { MemberResultOf(0,i,hist) } else { MemberResultOf(1,i,hist) })",
  )
  def(
    "zdynamic", "zdynamic(input,s) == (zphase(s) == Header && in_bits(input,cursor(s),3) && le_bits(input,cursor(s)+1,2) == 2)",
  )
  def(
    "zcommit",
    (
      #|zcommit(input,cap,s,run,(cmd : (Bool,ZState))) ==
      #| (if !advances(input,s,SND(cmd)) { MemberResultOf(1,0,history(s)) } else {
      #|  if !(produced(SND(cmd)) <= cap) { MemberResultOf(2,0,history(s)) } else {
      #|  if FST(cmd) { ztrailer(input,DIV(cursor(SND(cmd))+7,8),history(SND(cmd))) }
      #|  else { run(SND(cmd)) } } })
    ),
  )
  prim(
    "zscan",
    (
      #|zscan(0,input,cap,s) == MemberResultOf(6,0,history(s)) &&
      #|zscan(SUC(fuel),input,cap,s) ==
      #| (if zdynamic(input,s) { MemberResultOf(5,0,history(s)) } else {
      #|   zcommit(input,cap,s,(t : ZState) => zscan(fuel,input,cap,t),command(zwindow(input),input,s)) })
    ),
  )
  def(
    "zmember",
    (
      #|zmember(input,cap,size) ==
      #| (if size < 16 { MemberResultOf(4,0,NIL) } else {
      #|  if !zheader_valid(input) { MemberResultOf(1,0,NIL) } else {
      #|  if has_dictionary(input) { MemberResultOf(3,0,NIL) } else {
      #|    zscan(SUC(8*LENGTH(input)-16),input,cap,initial_state(16)) } } })
    ),
  )
  def(
    "zobserve",
    (
      #|zobserve(input,res) ==
      #| (if zkind(res) == 0 { check_trailer(input,zout(res),zpos(res)) } else {
      #|  if zkind(res) == 2 { OutputFull } else {
      #|  if zkind(res) == 3 { UnsupportedDictionary } else {
      #|  if zkind(res) == 6 { Exhausted } else { Invalid } } } })
    ),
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
  let scan = "zscan(n,input,cap,s)"
  let obs = [
    "zkind", "zobserve", "zout", "zpos", "resume_walk", "finish_member", "zdiv8",
  ].map(thm)
  let simp = seq([arw(obs), calc(), arw([])])
  let stop = lemma(
    "ztrailer_observe",
    input_vars +
    "∀ hist : \{bs}, zobserve(input,ztrailer(input,i,hist)) == check_trailer(input,REVERSE(hist),i)",
    seq([
      gen(),
      rw([thm("ztrailer")]),
      @class.cond_cases_tac,
      simp,
      arw([thm("check_trailer")]),
    ]),
  )
  let _ = lemma(
    "zscan_refines_walk",
    "∀ n : Num, ∀ input : \{bs}, ∀ cap : Num, ∀ s : ZState, zkind(\{scan}) == 5 || zobserve(input,\{scan}) == finish_member(walk(n,SOME(cap),zwindow(input),input,s),input)",
    seq([
      @nums.induct_tac,
      gen(),
      rw([thm("zscan"), thm("walk")]),
      @tactics.try_tac(solve(simp)),
      @class.cond_cases_tac,
      @tactics.try_tac(solve(simp)),
      rw(["step", "commit_command", "within_limit", "zcommit"].map(thm)),
      @tactics.repeat_tac(
        seq([
          @class.cond_cases_tac,
          rw([thm("resume_walk"), thm("finish_member"), stop]),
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
  let scanned = "zmember(input,cap,size)"
  let _ = lemma(
    "zmember_refines_spec",
    "∀ input : \{bs}, ∀ cap : Num, ∀ size : Num, 16 <= size → zkind(\{scanned}) == 5 || zobserve(input,\{scanned}) == spec_decode_into(input,cap)",
    seq([
      strip(),
      have("!((size : Num) < 16)", @int.asm_arith_tac),
      arw(
        ["zmember", "spec_decode_into", "decode", "inflate_raw"].map(thm) +
        [arith("∀ x : Num, 1+x == SUC(x)")],
      ),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
      @tactics.first(
        @list.List([
          solve(simp),
          seq([
            @tactics.mp_tac(
              at("zscan_refines_walk", [
                "SUC(8*LENGTH((input : \{bs}))-16)",
                "(input : \{bs})",
                "(cap : Num)",
                "initial_state(16)",
              ]),
            ),
            calc(),
            rw([]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

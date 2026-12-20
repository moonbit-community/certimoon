// This byte-aligned projection retains the committed prefix even on
// failure. The extra tag 5 marks the first unsupported block reached.
// A successful member has tag 0 until its checksum has been compared.

///|
let block_vars : String = input_vars + "∀ hist : \{bs}, ∀ cap : Num, "

///|
let block_end : String = "i+5+zlen(input,i)"

///|
let block_hist : String = "stored_bytes(zlen(input,i),input,i+5,hist)"

///|
let block_valid : String = "i+5 <= LENGTH(input) && \{block_end} <= LENGTH(input) && zlen(input,i)+zcompl(input,i) == 65535"

///|
let block_fits : String = "LENGTH(hist)+zlen(input,i) <= cap"

///|
fn define_stored() -> Unit raise {
  def("ztype", "ztype(input,i) == MOD(DIV(zbyte(input,i),2),4)")
  def("zfinal", "zfinal(input,i) == (MOD(zbyte(input,i),2) == 1)")
  def("zlen", "zlen(input,i) == zbyte(input,i+1)+256*zbyte(input,i+2)")
  def("zcompl", "zcompl(input,i) == zbyte(input,i+3)+256*zbyte(input,i+4)")
  @logic.datatype("storedResult", [("StoredResultOf", ["Num", "Num", bs])])
  for
    (name, term) in [
      ("zkind", "code"),
      ("zpos", "i"),
      ("zout", "REVERSE(hist)"),
    ] {
    prim(
      name,
      "\{name}(StoredResultOf(code,i,hist)) == \{term}",
      on="storedResult",
    )
  }
  def(
    "ztrailer",
    "ztrailer((input : \{bs}),i,hist) == (if i+4 <= LENGTH(input) { StoredResultOf(0,i,hist) } else { StoredResultOf(1,i,hist) })",
  )
  prim(
    "zscan",
    (
      #|zscan(0, input, cap, i, hist) == StoredResultOf(6,i,hist) &&
      #|zscan(SUC(fuel), input, cap, i, hist) ==
      #|  (if !(i < LENGTH(input)) { StoredResultOf(1,i,hist) } else {
      #|   if !(ztype(input,i) == 0) { StoredResultOf(5,i,hist) } else {
      $|   if !(\{block_valid}) { StoredResultOf(1,i,hist) } else {
      $|   if !(\{block_fits}) { StoredResultOf(2,i,hist) } else {
      $|   if zfinal(input,i) { ztrailer(input,\{block_end},\{block_hist}) }
      $|   else { zscan(fuel,input,cap,\{block_end},\{block_hist}) } } } } })
    ),
  )
  def(
    "stored_member",
    (
      #|stored_member(input,cap,size) ==
      #| (if size < 16 { StoredResultOf(4,0,NIL) } else {
      #|  if !zheader_valid(input) { StoredResultOf(1,0,NIL) } else {
      #|  if has_dictionary(input) { StoredResultOf(3,0,NIL) } else {
      #|    zscan(SUC(8*LENGTH(input)-16),input,cap,2,NIL) } } })
    ),
  )
  def(
    "stored_observe",
    (
      #|stored_observe(input,res) ==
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
      [1, 2, 3, 4].map(k => {
        @tactics.mp_tac(
          at("zbyte_bound", ["(input : \{bs})", "(i : Num)+\{k}"]),
        )
      }) +
      [@int.arith_tac],
    ),
  )
}

///|
fn stored_step() -> Unit raise {
  let a = @arith.thm("ADD_CLAUSES")
  let state = "ZState(8*i,hist,Header)"
  let step = "step(SOME(cap),window,input,\{state})"
  let vars = block_vars + "∀ window : Num, "
  let start = [
      "step", "command", "phase_command", "in_bits", "cursor", "zphase", "history",
      "zlast", "ztag_bits",
    ].map(thm) +
    [
      @equal.gsym(thm("ztype")),
      @equal.gsym(thm("zfinal")),
      arith("∀ i : Num, ∀ n : Num, (8*i+3 <= 8*n) == (i<n)"),
    ]
  let commit = [
      "bad_command", "initial_state", "commit_command", "advances", "within_limit",
      "produced", "cursor", "history", "stored_length",
    ].map(thm) +
    [
      @pair.thm("FST"),
      @pair.thm("SND"),
      @lists.thm("LENGTH"),
      arith("∀ n : Num, !(n < 0)"),
      a,
    ]
  let _ = lemma(
    "zstep_end",
    vars + "!(i < LENGTH(input)) → \{step} == Halt(Invalid)",
    seq([strip(), arw(start + commit)]),
  )
  let ok = "if zfinal(input,i) { Halt(Ok(REVERSE(\{block_hist}),8*(\{block_end}))) } else { Next(ZState(8*(\{block_end}),\{block_hist},Header)) }"
  let rws = start +
    ["block_command", "stored_command", "zdiv8", "zread16"].map(thm) +
    [
      arith("∀ i : Num, 8*(i+1)+16 == 8*(i+3)"),
      arith("∀ i : Num, i+1+1 == i+2"),
      arith("∀ i : Num, i+3+1 == i+4"),
      arith("∀ i : Num, i+1+4 == i+5"),
      arith("∀ i : Num, ∀ n : Num, (8*(i+1)+32 <= 8*n) == (i+5 <= n)"),
      arith("∀ i : Num, ∀ n : Num, 8*(i+1)+(32+8*n) == 8*(i+5+n)"),
      arith("∀ i : Num, ∀ n : Num, 8*(i+1)+32+8*n == 8*(i+5+n)"),
      arith("∀ x : Num, ∀ y : Num, (8*x <= 8*y) == (x <= y)"),
      arith("∀ i : Num, ∀ n : Num, 8*i < 8*(i+5+n)"),
      arith("∀ i : Num, ∀ n : Num, i <= i+n"),
    ]
  let _ = lemma(
    "zstep_stored",
    vars +
    "i < LENGTH(input) && ztype(input,i) == 0 → \{step} == (if !(\{block_valid}) { Halt(Invalid) } else { if !(\{block_fits}) { Halt(OutputFull) } else { \{ok} } })",
    seq([
      strip(),
      arw(rws),
      rw([@equal.gsym(thm("zlen")), @equal.gsym(thm("zcompl"))]),
      @class.bool_cases_tac(tm("(i : Num)+5 <= LENGTH((input : \{bs}))")),
      rw([]),
      @class.asm_cases_tac(
        tm("(i : Num)+5+zlen((input : \{bs}),i) <= LENGTH(input)"),
      ),
      arw([]),
      @class.asm_cases_tac(
        tm("zlen((input : \{bs}),(i : Num))+zcompl(input,i) == 65535"),
      ),
      arw(commit + rws),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(commit + rws)])),
      arw(commit + rws),
    ]),
  )
}

///|
fn prove_stored_refinement() -> Unit raise {
  let scan = "zscan(n,input,cap,i,hist)"
  let obs = [
    "zkind", "stored_observe", "zout", "zpos", "resume_walk", "finish_member", "zdiv8",
  ].map(thm)
  let simp = seq([arw(obs), calc(), arw([])])
  let stop = lemma(
    "ztrailer_observe",
    input_vars +
    "∀ hist : \{bs}, stored_observe(input,ztrailer(input,i,hist)) == check_trailer(input,REVERSE(hist),i)",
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
    "∀ n : Num, " +
    block_vars +
    "∀ window : Num, zkind(\{scan}) == 5 || stored_observe(input,\{scan}) == finish_member(walk(n,SOME(cap),window,input,ZState(8*i,hist,Header)),input)",
    seq([
      @nums.induct_tac,
      gen(),
      rw([thm("zscan"), thm("walk")]),
      @tactics.try_tac(solve(simp)),
      @class.asm_cases_tac(tm("(i : Num) < LENGTH((input : \{bs}))")),
      arw([]),
      @tactics.try_tac(solve(seq([asimp([thm("zstep_end")]), simp]))),
      @class.asm_cases_tac(tm("ztype((input : \{bs}),(i : Num)) == 0")),
      arw([]),
      @tactics.try_tac(solve(simp)),
      asimp([thm("zstep_stored")]),
      @tactics.repeat_tac(
        seq([
          @class.cond_cases_tac,
          rw([thm("resume_walk"), thm("finish_member"), thm("zdiv8"), stop]),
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
  let scanned = "stored_member(input,cap,size)"
  let _ = lemma(
    "stored_refines_spec",
    "∀ input : \{bs}, ∀ cap : Num, ∀ size : Num, 16 <= size → zkind(\{scanned}) == 5 || stored_observe(input,\{scanned}) == spec_decode_into(input,cap)",
    seq([
      strip(),
      have("!((size : Num) < 16)", @int.asm_arith_tac),
      arw(
        [
          "stored_member", "spec_decode_into", "decode", "inflate_raw", "initial_state",
        ].map(thm) +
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
                "2",
                "(NIL : \{bs})",
                "(cap : Num)",
                "zwindow((input : \{bs}))",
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

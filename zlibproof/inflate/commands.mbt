// Factor the spec's prospective command at each field boundary. The
// continuation keeps the original command cursor and history until all
// of its input, distance and capacity checks have succeeded.

///|
let token_phase = "Tokens(last == 1,ll,dl)"

///|
let scan_vars = "∀ seed : \{bs}, ∀ win : Num, ∀ input : \{bs}, ∀ cap : Num, ∀ fuel : Num, ∀ p : Num, ∀ hist : \{bs}, "

///|
fn command_rules() -> Unit raise {
  let run = "(t : ZState) => zscan(fuel,seed,win,input,cap,t)"
  let args = "seed,win,input,cap,fuel,start,hist,last,ll,dl"
  let window = "seed,win"
  let commit = (cmd : String) => {
    "zcommit(input,cap,ZState(start,hist,\{token_phase}),\{run},\{cmd})"
  }
  def(
    "zafter", "zafter(seed,win,input,cap,fuel,p,hist,last) == (if last == 1 { zend(DIV(p+7,8),hist) } else { zscan(fuel,seed,win,input,cap,ZState(p,hist,Header)) })",
  )
  def(
    "ztoken",
    "ztoken(\{args},tok) == " +
    commit("token_command(\{window},input,hist,last == 1,ll,dl,tok)"),
  )
  def(
    "zlength",
    "zlength(\{args},p,j) == " +
    commit("length_command(\{window},input,p,hist,\{token_phase},dl,j)"),
  )
  def(
    "zdistance",
    "zdistance(\{args},n,tok) == " +
    commit("distance_command(\{window},input,hist,\{token_phase},n,tok)"),
  )
  def(
    "zmatch",
    "zmatch(\{args},n,p,offset) == " +
    commit("match_command(\{window},hist,\{token_phase},p,n,offset)"),
  )
  let _ = lemma(
    "ztoken_scan",
    scan_vars +
    "∀ last : Num, ∀ literals : \{ns}, ∀ distances : \{ns}, zscan(SUC(fuel),seed,win,input,cap,ZState(p,hist,Tokens(last == 1,literals,distances))) == ztoken(seed,win,input,cap,fuel,p,hist,last,literals,distances,zsearch(input,p,literals,0,0))",
    rw(
      [
        "zscan", "seed_command", "zphase", "cursor", "history", "phase_command",
        "ztoken", "zsearch_start",
      ].map(thm) +
      [
        @ind_types.distinctness("phase"),
        @equal.gsym(@ind_types.distinctness("phase")),
      ],
    ),
  )
  let compl = lemma(
    "zcompl_read",
    input_vars + "zlen(input,i+2) == zcompl(input,i)",
    rw([thm("zlen"), thm("zcompl"), arith("∀ i : Num, i+2+1 == i+3")]),
  )
  let front = "zscan(SUC(fuel),seed,win,input,cap,ZState(p,hist,Header))"
  let end = "8*(i+4+zlen(input,i))"
  let out = "stored_bytes(zlen(input,i),input,i+4,hist)"
  let tag = "le_bits(input,p+1,2)"
  def(
    "zstored",
    "zstored(seed,win,input,cap,fuel,i,hist,last) == (if !(i+4 <= LENGTH(input) && i+4+zlen(input,i) <= LENGTH(input) && zlen(input,i)+zcompl(input,i) == 65535) { MemberResultOf(1,0,hist) } else { if !(LENGTH(hist)+zlen(input,i) <= cap) { MemberResultOf(2,0,hist) } else { zafter(seed,win,input,cap,fuel,\{end},\{out},last) } })",
  )
  let _ = lemma(
    "zstored_scan",
    scan_vars +
    "∀ i : Num, p+3 <= 8*LENGTH(input) && DIV(p+3+7,8) == i && \{tag} == 0 → \{front} == zstored(seed,win,input,cap,fuel,i,hist,stream_bit(input,p))",
    seq([
      strip(),
      have(
        "(p : Num) < 8*((i : Num)+4+zlen((input : \{bs}),i))",
        seq([
          @tactics.mp_tac(at("align_byte_bounds", ["(p : Num)+3"])),
          arw([thm("align_byte")]),
          @int.asm_arith_tac,
        ]),
      ),
      arw(
        header_rules() +
        [
          "stored_command", "align_byte", "zdiv8", "zread16", "zafter", "zstored",
        ].map(thm) +
        [
          arith("∀ i : Num, 8*i+16 == 8*(i+2)"),
          arith("∀ i : Num, i+2+1 == i+3"),
          arith("∀ i : Num, ∀ n : Num, (8*i+32 <= 8*n) == (i+4 <= n)"),
          arith("∀ i : Num, ∀ n : Num, 8*i+(32+8*n) == 8*(i+4+n)"),
          arith("∀ i : Num, ∀ n : Num, 8*i+32+8*n == 8*(i+4+n)"),
          arith("∀ i : Num, ∀ n : Num, (8*i <= 8*n) == (i<=n)"),
          @equal.gsym(thm("zlen")),
          @equal.gsym(thm("zcompl")),
        ],
      ),
      calc(),
      rw([compl]),
      @class.asm_cases_tac(tm("(i : Num)+4 <= LENGTH((input : \{bs}))")),
      @class.asm_cases_tac(
        tm("(i : Num)+4+zlen((input : \{bs}),i) <= LENGTH(input)"),
      ),
      @class.asm_cases_tac(
        tm("zlen((input : \{bs}),(i : Num))+zcompl(input,i) == 65535"),
      ),
      arw(
        commit_rules() +
        [
          thm("zdiv8"),
          arith("∀ i : Num, ∀ n : Num, (8*i <= 8*n) == (i<=n)"),
        ],
      ),
      @tactics.repeat_tac(
        seq([
          @class.cond_cases_tac,
          arw(
            commit_rules() +
            [
              thm("zdiv8"),
              arith("∀ i : Num, ∀ n : Num, (8*i <= 8*n) == (i<=n)"),
            ],
          ),
        ]),
      ),
      arw(commit_rules()),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn header_rules() -> Array[@kernel.Thm] {
  [
    "zscan", "seed_command", "phase_command", "cursor", "history", "zphase", "in_bits",
    "block_command",
  ].map(thm)
}

///|
fn commit_rules() -> Array[@kernel.Thm] raise {
  [
    "zcommit", "advances", "history", "cursor", "produced", "initial_state", "bad_command",
    "stored_length", "copy_length",
  ].map(thm) +
  [
    @pair.thm("FST"),
    @pair.thm("SND"),
    @lists.thm("LENGTH"),
    arith("∀ x : Num, !(x < 0)"),
    arith("∀ x : Num, x <= SUC(x)"),
    arith("∀ x : Num, ∀ y : Num, x <= x+y"),
  ]
}

// A suspension can be partway through a single RFC 1951 command. Keep
// the last command boundary as a witness. Replaying that command on any
// suffix accounts for a partial header, token, stored run or match.

///|
fn sd_partial_rules() -> Unit raise {
  let c = "(c : \{bs})"
  let s = "(state : \{bs})"
  let lens = "(lens : \{sd_ns})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let n = "(n : Num)"
  let vars = "∀ state : \{bs}, ∀ c : \{bs}, ∀ p : Num, ∀ q : Num, "
  let z = "(z : \{bs})"
  // A fresh zero-bit extra field completes without entering the reader
  // loop. Only a proper nonempty prefix may be left by starvation.
  def(
    "sd_field_prefix",
    "sd_field_prefix(\{s},\{c},\{p},\{q},\{n}) == " +
    "(q == p+sd_at(state,68) && q <= 8*LENGTH(c) && (sd_at(state,68) == 0 || sd_at(state,68) < n) && " +
    "sd_at(state,64) == le_bits(c,p,sd_at(state,68)) && sd_at(state,76) == 0)",
  )
  let _ = lemma(
    "sd_field_extension",
    vars +
    "∀ n : Num, ∀ z : \{bs}, sd_field_prefix(state,c,p,q,n) → " +
    "le_bits(APPEND(c,z),p,n) == sd_at(state,64)+EXP(2,sd_at(state,68))*le_bits(APPEND(c,z),q,n-sd_at(state,68))",
    seq([rw([thm("sd_field_prefix")]), strip, sd_prefix_resume(c, z, p, s, n)]),
    kind="theorem",
  )
  // A legal empty distance tree starts at its search limit. Its first
  // lookup rejects a match immediately, without fetching another byte.
  def(
    "sd_code_prefix",
    "sd_code_prefix(\{s},\{c},\{p},\{q},\{lens},\{n}) == " +
    "(q == p+sd_at(state,76) && q <= 8*LENGTH(c) && (sd_at(state,76) == 0 || sd_at(state,76) < sd_search_limit(lens,n)) && " +
    "sd_at(state,76) < n && sd_at(state,72) == fixed_prefix(sd_at(state,76),c,p) && " +
    "dec_misses(sd_at(state,76),c,p,lens) && sd_at(state,68) == 0)",
  )
  let depth = "sd_at(\{s},76)"
  let _ = lemma(
    "sd_code_extension",
    vars +
    "∀ lens : \{sd_ns}, ∀ n : Num, ∀ z : \{bs}, sd_code_prefix(state,c,p,q,lens,n) → " +
    "decode_symbol(APPEND(c,z),p,lens,n) == huff_search(n-sd_at(state,76),APPEND(c,z),q,lens,sd_at(state,76)+1,sd_at(state,72))",
    seq([
      rw([thm("sd_code_prefix")]),
      strip,
      @logic.have(
        "\{p}+\{depth} <= 8*LENGTH(\{c}) && \{depth}+(\{n}-\{depth}) == n",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @tactics.mp_tac(
        at("dec_huffman_resume", [depth, c, z, p, lens, "\{n}-\{depth}"]),
      ),
      arw([]),
    ]),
    kind="theorem",
  )
}

///|
fn sd_prefix_resume(
  c : String,
  z : String,
  p : String,
  s : String,
  n : String,
) -> @tactics.Tactic raise {
  let used = "sd_at(\{s},68)"
  seq([
    @logic.have(
      "\{p}+\{used} <= 8*LENGTH(\{c}) && \{used}+(\{n}-\{used}) == n",
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    @tactics.mp_tac(at("dec_field_resume", [c, z, p, used, "\{n}-\{used}"])),
    arw([]),
  ])
}

///|
fn sd_header_rep() -> Unit raise {
  let s = "(state : \{bs})"
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let tree = "(tree : \{sd_ns})"
  let nt = "(target : Num)"
  let w = (off : Int32) => "sd_at(state,\{off})"
  let ph = w(12)
  let idx = w(100)
  let r = w(104)
  let sub = w(108)
  let cl = w(96)
  let nl = w(88)
  let nd = w(92)
  // The induction counts completed runs. A suspended repeat has consumed
  // its symbol only and is kept outside this relation.
  let runs = "(sd_runs : (Num,\{bs},Num,\{sd_ns},Num,Num,\{sd_ns}) -> Bool)(0,c,p,tree,target,q,lens) == (q == p && lens == NIL) && " +
    "sd_runs(SUC(k),c,p,tree,target,q,lens) == (∃ a : Num, ∃ prev : \{sd_ns}, ∃ count_ : Num, ∃ width : Num, " +
    "sd_runs(k,c,p,tree,target,a,prev) && " +
    "read_run(c,prev,decode_symbol(c,a,tree,7)) == (q,count_,width) && " +
    "0 < count_ && LENGTH(prev)+count_ <= target && lens == APPEND(prev,REPLICATE(count_,width)))"
  @logic.record(
    "sd_runs",
    @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(tm(runs)),
    kind="definition",
  )
  let _ = lemma(
    "sd_runs_bound",
    "∀ k : Num, ∀ c : \{bs}, ∀ p : Num, ∀ tree : \{sd_ns}, ∀ target : Num, ∀ q : Num, ∀ lens : \{sd_ns}, " +
    "sd_runs(k,c,p,tree,target,q,lens) → k <= LENGTH(lens) && LENGTH(lens) <= target",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          rw([thm("sd_runs")]),
          strip,
          arw([@lists.thm("LENGTH")]),
          @int.arith_tac,
        ]),
        seq([
          rw([thm("sd_runs")]),
          strip,
          @tactics.first_x_assum(t => {
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List(
                  [c, p, tree, nt, "(a : Num)", "(prev : \{sd_ns})"].map(tm),
                ),
                t,
              ),
            )
          }),
          arw([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH_REPLICATE")]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  def(
    "sd_rle_prefix",
    "sd_rle_prefix(\{s},\{c},\{p},\{q},\{tree},\{nt}) == " +
    "(valid_code_tree(tree) && sd_widths(state,576,tree) && sd_canonical(state,640,tree,7) && " +
    "(∃ k : Num, ∃ a : Num, ∃ lens : \{sd_ns}, sd_runs(k,c,p,tree,target,a,lens) && " +
    "LENGTH(lens) == \{idx} && \{idx} < target && sd_widths(state,256,lens) && " +
    "(if \{r} == 0 { sd_code_prefix(state,c,a,q,tree,7) } else { " +
    "∃ b : Num, decode_symbol(c,a,tree,7) == (\{r},b) && 0 < b && " +
    "sd_field_prefix(state,c,b,q,if \{r} == 16 { 2 } else if \{r} == 17 { 3 } else { 7 }) })))",
  )
  let counts = "\{nl} == 257+le_bits(c,p,5) && \{nd} == 1+le_bits(c,p+5,5) && \{cl} == 4+le_bits(c,p+10,4)"
  def(
    "sd_dynamic_prefix",
    "sd_dynamic_prefix(\{s},\{c},\{p},\{q}) == (\{sub} == 0 && " +
    "(if \{ph} == 5 { \{r} == 0 && sd_field_prefix(state,c,p,q,14) } else { \{counts} && " +
    "(if \{ph} == 6 { \{r} == 0 && sd_widths(state,576,cl_lengths(c,p+14,\{idx})) && " +
    "sd_field_prefix(state,c,p+14+3*\{idx},q,3) } else { \{ph} == 7 && " +
    "sd_rle_prefix(state,c,p+14+3*\{cl},q,cl_lengths(c,p+14,\{cl}),\{nl}+\{nd}) }) }))",
  )
  let part = "(part : \{bs})"
  let len = "le_bits(c,p,16)"
  def(
    "sd_stored_prefix",
    "sd_stored_prefix(\{s},\{c},\{p},\{q},\{part}) == (if \{ph} == 3 { part == NIL && " +
    "(if \{sub} == 0 { sd_field_prefix(state,c,p,q,16) } else { \{w(80)} == \{len} && sd_field_prefix(state,c,p+16,q,16) }) } " +
    "else { \{ph} == 4 && \{sub} == 0 && \{len}+le_bits(c,p+16,16) == 65535 && " +
    "LENGTH(part)+\{w(80)} == \{len} && part == take(LENGTH(part),drop(DIV(p,8)+4,c)) && " +
    "q == p+32+8*LENGTH(part) && \{w(68)} == 0 && \{w(76)} == 0 })",
  )
  def(
    "sd_header_prefix",
    "sd_header_prefix(\{s},\{c},\{p},\{q},\{part}) == " +
    "(if \{ph} == 2 { part == NIL && \{r} == 0 && sd_field_prefix(state,c,p,q,3) } else { " +
    "p+3 <= q && \{w(16)} == stream_bit(c,p) && " +
    "((le_bits(c,p+1,2) == 0 && \{r} == 0 && sd_stored_prefix(state,c,align_byte(p+3),q,part)) || " +
    "(le_bits(c,p+1,2) == 2 && part == NIL && sd_dynamic_prefix(state,c,p+3,q))) })",
  )
}

///|
fn sd_token_rep() -> Unit raise {
  let s = "(state : \{bs})"
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let seed = "(seed : \{bs})"
  let h = "(h : \{bs})"
  let part = "(part : \{bs})"
  let ll = "(ll : \{sd_ns})"
  let dd = "(dd : \{sd_ns})"
  let w = (off : Int32) => "sd_at(state,\{off})"
  let sub = w(108)
  let ph = w(12)
  let prefix = "\{s},\{c},\{seed},\{h},\{part},\{p},\{q},\{dd}"
  let token = "\{ph} == 8 && part == NIL"
  let lit = "\{token} && \{sub} == 1 && sym < 256 && \{w(112)} == sym && q == a && \{w(68)} == 0 && \{w(76)} == 0"
  let extra = (field : String, index : String, from : String) => {
    let k = "EL(\{index},\{field}_extra)"
    "\{w(112)} == EL(\{index},\{field}_base) && \{w(116)} == \{k} && sd_field_prefix(state,c,\{from},q,\{k})"
  }
  let distance = "EL(sym,dist_base)+le_bits(c,a,EL(sym,dist_extra))"
  let copy = "\{ph} == 9 && \{sub} == 0 && \{w(68)} == 0 && \{w(76)} == 0 && " +
    "q == a+EL(sym,dist_extra) && \{w(84)} == \{distance} && 1 <= \{w(84)} && \{w(84)} <= LENGTH(h)+LENGTH(seed) && \{w(84)} <= \{w(44)} && " +
    "LENGTH(part)+\{w(80)} == len && REVERSE(APPEND(h,part)) == seed_copy(LENGTH(part),\{w(84)},REVERSE(h),seed)"
  def(
    "sd_distance_prefix",
    "sd_distance_prefix(\{prefix},(len : Num)) == " +
    "((\{token} && \{w(80)} == len && \{sub} == 3 && sd_code_prefix(state,c,p,q,dd,15)) || " +
    "(∃ sym : Num, ∃ a : Num, decode_symbol(c,p,dd,15) == (sym,a) && p < a && sym < 30 && " +
    "((\{token} && \{w(80)} == len && \{sub} == 4 && \{extra("dist","sym","a")}) || (\{copy}))))",
  )
  let match_ = "∃ i : Num, i < 29 && sym == 257+i && " +
    "((\{token} && \{sub} == 2 && \{extra("len","i","a")}) || " +
    "sd_distance_prefix(state,c,seed,h,part,a+EL(i,len_extra),q,dd,EL(i,len_base)+le_bits(c,a,EL(i,len_extra))))"
  def(
    "sd_token_prefix",
    "sd_token_prefix(\{prefix},\{ll}) == (sd_alphabets(state,ll,dd) && \{w(104)} == 0 && " +
    "((\{token} && \{sub} == 0 && sd_code_prefix(state,c,p,q,ll,15)) || " +
    "(∃ sym : Num, ∃ a : Num, decode_symbol(c,p,ll,15) == (sym,a) && p < a && ((\{lit}) || (\{match_})))))",
  )
}

///|
fn sd_representation() -> Unit raise {
  let s = "(state : \{bs})"
  let v = "(v : StreamDecState)"
  let c = "(c : \{bs})"
  let seed = "(seed : \{bs})"
  let h = "(h : \{bs})"
  let part = "(part : \{bs})"
  let out = "(out : \{bs})"
  let p = "(p : Num)"
  let phase = "(phase : Phase)"
  let win = "(win : Num)"
  let ip = "APPEND(c,z)"
  let limit = "SOME(LENGTH(out)+cap)"
  let walk = "seed_walk(1+(8*LENGTH(\{ip})-p),seed,\{limit},win,\{ip},ZState(p,REVERSE(h),phase))"
  def(
    "sd_boundary",
    "sd_boundary(\{v},\{seed},\{win},\{c},\{out},\{h},\{p},\{phase}) == " +
    "(p <= dec_bits(v) && LENGTH(h) <= 258*p && " +
    "(∀ z : \{bs}, ∀ cap : Num, finish_flate(\{walk}) == dec_lift(dec_resume(v,z,cap),c,out)))",
    doc="At the start of the current command, h is the already committed output. Resuming the one-shot walk there includes any part of that command already delivered by streaming.",
  )
  let _ = lemma(
    "sd_dec_start_32768",
    "∀ seed : \{bs}, dec_start_win(seed,32768) == dec_start(seed)",
    rw([thm("dec_start_win"), thm("dec_start"), thm("spec_flate_win_32768")]),
  )
  let _ = lemma(
    "sd_boundary_start",
    "∀ seed : \{bs}, ∀ win : Num, sd_boundary(dec_start_win(seed,win),seed,win,NIL,NIL,NIL,0,Header)",
    seq([
      rw(
        [
          "sd_boundary", "dec_start_win", "dec_bits", "dec_resume", "dec_lift_empty",
          "spec_flate_win_into", "inflate_raw_seeded", "initial_state",
        ].map(thm) +
        [
          @lists.thm("LENGTH"),
          @lists.thm("APPEND"),
          @lists.thm("REVERSE"),
          @arith.thm("ADD_CLAUSES"),
          @arith.thm("MULT_CLAUSES"),
          @arith.thm("LE_0"),
        ],
      ),
    ]),
    kind="theorem",
  )
  def(
    "sd_command",
    "sd_command(\{s},\{seed},\{c},\{h},\{part},\{p},(q : Num),\{phase}) == " +
    "((phase == Header && sd_header_prefix(state,c,p,q,part)) || " +
    "(∃ ll : \{sd_ns}, ∃ dd : \{sd_ns}, phase == Tokens(sd_at(state,16) == 1,ll,dd) && " +
    "sd_token_prefix(state,c,seed,h,part,p,q,dd,ll)))",
  )
  def(
    "sd_residual",
    "sd_residual(\{s},\{v},\{seed},\{c},\{out}) == " +
    "(dec_exact(v,LENGTH(c)) && dec_hold(v) == le_bits(c,dec_bits(v),dec_width(v)) && " +
    "sd_at(state,48) == dec_hold(v) && sd_at(state,52) == dec_width(v) && " +
    "dec_credit(v)+LENGTH(out) == 2064*LENGTH(c) && sd_at(state,40) == MOD(LENGTH(out),4294967296) && " +
    "sd_history(state,seed,out) && (∃ p : Num, ∃ h : \{bs}, ∃ part : \{bs}, ∃ phase : Phase, " +
    "out == APPEND(h,part) && sd_boundary(v,seed,sd_at(state,44),c,out,h,p,phase) && sd_command(state,seed,c,h,part,p,dec_bits(v),phase)))",
  )
  def(
    "sd_running_rep",
    "sd_running_rep(\{s},\{v}) == (40960 <= LENGTH(state) && sd_running(state) && " +
    "(∃ seed : \{bs}, ∃ c : \{bs}, ∃ out : \{bs}, sd_residual(state,v,seed,c,out)))",
  )
  def(
    "sd_rep",
    "sd_rep(\{s},\{v}) == (40960 <= LENGTH(state) && sd_valid(state) && 2 <= sd_at(state,12) && sd_at(state,12) <= 9 && " +
    "(∃ seed : \{bs}, ∃ c : \{bs}, ∃ out : \{bs}, sd_residual(state,v,seed,c,out)))",
    doc="Representation of a suspended decoder. The witnesses never occur in linear memory. Only occupied ring slots, completed widths, live table rows and the current command prefix constrain scratch bytes.",
  )
  let _ = lemma(
    "sd_rep_live",
    "∀ state : \{bs}, ∀ v : StreamDecState, ∀ seed : \{bs}, sd_rep(state,v) → sd_live(sd_rep,state,seed,v)",
    seq([
      gen,
      @tactics.disch_tac,
      rw([thm("sd_live")]),
      @tactics.disj2_tac,
      arw([]),
      @tactics.undisch_tac(tm("sd_rep(\{s},\{v})")),
      rw([thm("sd_rep"), thm("sd_residual")]),
      strip,
      arw([]),
    ]),
    kind="theorem",
  )
}

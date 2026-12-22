// Framing does not roll back a successfully decoded command prefix.
// A complete trailer publishes both metadata words before the checksum.

///|
fn define_member() -> Unit raise {
  def("zready","zready(input,size) == (!(size < 4096) && zheader_valid(input) && !has_dictionary(input))")
  def("zearly","zearly(input,size) == (if size < 4096 { MemberResultOf(4,0,NIL) } else if !zheader_valid(input) { MemberResultOf(1,0,NIL) } else { MemberResultOf(3,0,NIL) })")
  def("zhead","zhead(input,size) == (if zready(input,size) { word(zwindow(input)) } else { zmember_ret(zearly(input,size)) })")
  def("zframed",
    "zframed(input,r) == (if zkind(r) == 0 && !(zpos(r)+4 <= LENGTH(input)) { MemberResultOf(1,zpos(r),REVERSE(zout(r))) } else { r })")
  def("zmember","zmember(input,cap,size) == (if zready(input,size) { zframed(input,zraw(input,cap,size,zwindow(input),2,NIL)) } else { zearly(input,size) })")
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
}

///|
fn prove_member_refinement() -> Unit raise {
  let scan = "zscan(n,NIL,zwindow(input),input,cap,s)"
  let obs = [
    "zkind", "zobserve", "zout", "zpos", "resume_walk", "finish_member", "zdiv8", "zframed", "zend",
  ].map(thm)
  let simp = seq([arw(obs), calc(), arw(obs), calc(), arw([])])
  let stop = lemma(
    "ztrailer_observe",
    input_vars +
    "∀ hist : \{bs}, zobserve(input,zframed(input,zend(i,hist))) == check_trailer(input,REVERSE(hist),i)",
    seq([
      gen(),
      rw(["zframed","zend","zkind","zpos","zout"].map(thm)+[@lists.thm("REVERSE_REVERSE")]),
      @class.cond_cases_tac,
      simp,
      arw([thm("check_trailer")]),
    ]),
  )
  let _ = lemma(
    "zframed_refines_walk",
    "∀ n : Num, ∀ input : \{bs}, ∀ cap : Num, ∀ s : ZState, zobserve(input,zframed(input,\{scan})) == finish_member(walk(n,SOME(cap),zwindow(input),input,s),input)",
    seq([
      @nums.induct_tac,
      gen(),
      rw([thm("zscan"), thm("walk"),thm("seed_command"),thm("command")]),
      @tactics.try_tac(solve(simp)),
      rw(["step", "commit_command", "within_limit", "zcommit","command"].map(thm)),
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
    "∀ input : \{bs}, ∀ cap : Num, ∀ size : Num, 4096 <= size → zobserve(input,\{scanned}) == spec_decode_into(input,cap)",
    seq([
      strip(),
      have("!((size : Num) < 4096)", @int.asm_arith_tac),
      arw(["zmember","zready","zearly","zraw","spec_decode_into","decode","inflate_raw"].map(thm)+
        [arith("∀ x : Num, 1+x == SUC(x)"),arith("8*2 == 16")]),
      @class.bool_cases_tac(tm("zheader_valid(\{source})")),
      @class.bool_cases_tac(tm("has_dictionary(\{source})")),
      rw([thm("zframed_refines_walk")]),simp,
    ]),
    kind="theorem",
  )
}

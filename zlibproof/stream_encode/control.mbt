// Numeric projection of one call. "left" and "room" are the unconsumed
// parts of the original slices. The price of a block is indexed by the
// remaining input immediately after its emission. Index zero is final.
// The proof is uniform in these prices, including stored fallbacks.

///|
let reply_ty = "(Num,Num,Num,Num,Num,Num)"

///|
let run_args = "phase,pos,pending,left,room,action,price,tail"

///|
let run_pre = "phase == 1 || ((phase == 2 || (phase == 3 && pending == 0)) && pos == 0 && left == 0 && action == 1) || (phase == 4 && left == 0 && action == 2)"

///|
let run_vars : String = "∀ phase : Num, ∀ pos : Num, ∀ pending : Num, ∀ left : Num, ∀ room : Num, "+
  "∀ action : Num, ∀ price : (Num) -> Num, ∀ tail : Num, "

///|
fn control_rules() -> Unit raise {
  let ret = ["status","phase","pos","pending","left","room"]
  let ty = "(r : \{reply_ty})"
  let mut rest = ty
  for i,name in ret {
    let get = if i == 5 {rest} else {"FST(\{rest})"}
    def("se_"+name,"se_\{name}(\{ty}) == \{get}")
    rest = "SND(\{rest})"
  }
  def("se_result","se_result(n,cap,action,\{ty}) == "+
    "(se_left(r) <= n && se_room(r) <= cap && se_pos(r) <= 32768 && se_pending(r) <= 32800 && "+
    "((se_status(r) == 0 && action == 1 && se_phase(r) == 3 && se_pos(r) == 0 && se_left(r) == 0 && se_pending(r) == 0) || "+
    "(se_status(r) == 1 && action == 0 && se_phase(r) == 1 && se_left(r) == 0 && se_pending(r) == 0) || "+
    "(se_status(r) == 4 && action == 2 && se_phase(r) == 1 && se_pos(r) == 0 && se_left(r) == 0 && se_pending(r) == 0) || "+
    "(se_status(r) == 2 && se_room(r) == 0 && 0 < se_pending(r) && "+
    "(se_phase(r) == 1 || (se_phase(r) == 2 && action == 1 && se_left(r) == 0 && se_pos(r) == 0) || (se_phase(r) == 4 && action == 2 && se_left(r) == 0)))))")
  let more = "left+pos-32768"
  let body = "if room < pending { (2,phase,pos,pending-room,left,0) } "+
    "else if phase == 4 { (4,1,0,0,0,room-pending) } "+
    "else if !(phase == 1) { (0,3,0,0,0,room-pending) } "+
    "else if 32768 < left+pos { se_run(k,1,0,price(\{more}),\{more},room-pending,action,price,tail) } "+
    "else if action == 0 { (1,1,left+pos,0,0,room-pending) } "+
    "else if action == 2 { se_run(k,4,left+pos,(if left+pos == 0 { 0 } else { price(0) })+6,0,room-pending,action,price,tail) } "+
    "else { se_run(k,2,0,price(0)+tail,0,room-pending,action,price,tail) }"
  let rec = @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(tm(
    "se_run(0,\{run_args}) == ((9,0,0,0,0,0) : \{reply_ty}) && "+
    "se_run(SUC(k),\{run_args}) == (\{body})"))
  @logic.record("se_run",rec,kind="definition",
    doc="Clocked drain, fill, slide, sync-flush and finish loop. Status 9 marks fuel exhaustion, which the step theorem excludes.")
  let ok = "(\{run_pre}) && left <= n && room <= cap && action <= 2 && "+
    "pos <= 32768 && pending <= 32800 && tail <= 8 && (∀ j : Num, price(j) <= 32774)"
  let result = "se_result(n,cap,action,se_run(k,\{run_args}))"
  let rank = "se_rank(left,pos,phase == 1)"
  let prop = "∀ k : Num, ∀ n : Num, ∀ cap : Num, "+run_vars+"\{ok} && \{rank} < k → \{result}"
  let defs = ret.map(v=>thm("se_"+v))+[thm("se_result"),@pair.thm("FST"),@pair.thm("SND")]
  let leaf = seq([rw(defs),@tactics.conv_tac(@calc_num.num_reduce_conv),rw([]),@int.asm_arith_tac])
  let recurse = (j : String)=>seq([
    @tactics.first_assum(t=>@tactics.match_mp_tac(t)),
    have("(price : (Num) -> Num)(\{j}) <= 32774",@tactics.first_assum(t=>@tactics.match_accept_tac(t))),
    @tactics.undisch_tac(tm("se_rank((left : Num),(pos : Num),(phase : Num) == 1) < SUC((k : Num))")),
    arw([thm("se_rank"),arith("!(2 == 1) && !(4 == 1)")]),
    @tactics.try_tac(@tactics.disch_tac),@tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(@list.List([@tactics.first_assum(t=>@tactics.accept_tac(t)),@int.asm_arith_tac])),
  ])
  let branch = (yes : @tactics.Tactic,no : @tactics.Tactic)=>@tactics.thenl(@class.cond_cases_tac,@list.List([yes,no]))
  let _ = lemma("se_run_total",prop,
    @tactics.thenl(@nums.induct_tac,@list.List([
      rw([arith("∀ a : Num, !(a < 0)")]),
      seq([gen,@tactics.disch_tac,@logic.split_conjs(),
        @simp.once_rewrite_tac(ths([rec])),
        branch(leaf,branch(leaf,branch(leaf,branch(recurse("(left : Num)+(pos : Num)-32768"),
          branch(leaf,branch(recurse("0"),recurse("0")))))))]),
    ])),kind="theorem")
}

///|
fn reference_step() -> Unit raise {
  let args = "phase,pos,pending,n,cap,action,price,tail"
  let call = "se_run(n+pos+2,\{args})"
  let ok = run_pre.replace_all(old="left",new="n")
  let vars = run_vars.replace_all(old="left",new="n").replace_all(old="room",new="cap")
  let pre = "(\{ok}) && action <= 2 && pos <= 32768 && pending <= 32800 && "+
    "tail <= 8 && (∀ j : Num, price(j) <= 32774)"
  let _ = lemma("se_step_reference",vars+pre+" → se_result(n,cap,action,\{call})",
    seq([gen,@tactics.disch_tac,@logic.split_conjs(),@tactics.match_mp_tac(thm("se_run_total")),
      arw([@arith.thm("LE_REFL"),thm("se_rank")]),@tactics.repeat_tac(@class.cond_cases_tac),@int.asm_arith_tac]),kind="theorem",doc="An explicit iteration bound for the arithmetic projection. The result contains status, phase, position, pending length and the unconsumed portions of both slices.")
  let _ = lemma("se_done_idempotent","∀ cap : Num, ∀ price : (Num) -> Num, ∀ tail : Num, "+
    "se_run(2,3,0,0,0,cap,1,price,tail) == (0,3,0,0,0,cap)",
    seq([rw([arith("2 == SUC(SUC(0))"),thm("se_run"),arith("∀ n : Num, !(n < 0)"),arith("!(3 == 4) && !(3 == 1)"),arith("∀ n : Num, n-0 == n")])]))
}

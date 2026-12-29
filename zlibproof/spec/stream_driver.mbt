// A driver sees a queue of chunks and the remaining wire bytes. The
// producer may request output at any point inside the first chunk. The
// two schedules u and v select how much input was accepted if output
// filled and how much output is ready otherwise. They need no fairness
// hypothesis. Only the caller's capacity schedule must be positive.

///|
let chunks_ty = "List[\{bs}]"

///|
let sched_ty = "(Num) -> Num"

///|
let stream_args = "∀ cs : \{chunks_ty}, ∀ left : \{bs}, "

///|
let stream_schedule = "∀ caps : \{sched_ty}, ∀ u : \{sched_ty}, ∀ v : \{sched_ty}, ∀ i : Num, "

///|
fn stream_driver_rules() -> Unit raise {
  let l = @lists.thm
  let cs = "(cs : \{chunks_ty})"
  let left = "(left : \{bs})"
  prim("stream_flat","stream_flat((NIL : \{chunks_ty})) == (NIL : \{bs}) && "+
    "stream_flat(CONS(x,cs)) == APPEND(x,stream_flat(cs))",on="list")
  def("stream_enc_inv",
    "stream_enc_inv(input,wire,cs,\{left},seen,sent) == "+
    "(input == APPEND(seen,stream_flat(cs)) && wire == APPEND(sent,left))",
    doc="The accepted prefix and the unconsumed input queue reconstruct the input. Delivered bytes and all bytes still to come reconstruct the wire.")
  def("stream_done","stream_done(\{cs},\{left},cap) == (cs == NIL && LENGTH(left) <= cap)")
  // p is ready output before capacity clipping. Equality can empty
  // pending exactly, in which case the call can still return NeedInput.
  def("stream_wait","stream_wait(\{cs},\{left},cap,p) == (cs == NIL || (cap < p && cap <= LENGTH(left)))")
  def("stream_used","stream_used(\{cs},b,n) == (if cs == NIL { NIL } else if b { take(n,HD(cs)) } else { HD(cs) })")
  def("stream_queue","stream_queue(\{cs},b,n) == (if cs == NIL { NIL } else if b { CONS(drop(n,HD(cs)),TL(cs)) } else { TL(cs) })")
  def("stream_count","stream_count(\{left},cap,b,p) == (if b { cap } else if p <= LENGTH(left) { p } else { LENGTH(left) })")
  let b = "stream_wait(cs,left,cap,p)"
  let k = "stream_count(left,cap,\{b},p)"
  let q = "stream_queue(cs,\{b},n)"
  let used = "stream_used(cs,\{b},n)"
  let remaining = "drop(\{k},left)"
  let vars = stream_args+"∀ cap : Num, ∀ n : Num, ∀ p : Num, "
  let more = "0 < cap && !stream_done(cs,left,cap)"
  let pieces = ["stream_done","stream_wait","stream_count","stream_used","stream_queue","stream_flat",
    "stream_enc_inv","bulk_join","length_drop"].map(thm)+[l("HD"),l("TL"),l("NOT_CONS_NIL"),l("APPEND"),
      l("LENGTH"),l("APPEND_ASSOC")]
  let _ = lemma("stream_step_progress",vars+more+" → "+
    "stream_enc_inv(stream_flat(cs),left,\{q},\{remaining},\{used},take(\{k},left)) && "+
    "LENGTH(\{q})+LENGTH(\{remaining}) < LENGTH(cs)+LENGTH(left) && \{k} <= cap && \{k} <= LENGTH(left)",
    seq([gz_gen,@tactics.struct_cases_tac(@bool.ispec(tm(cs),@ind_types.cases("list"))),
      rw(pieces),gz_split(pieces),@int.asm_arith_tac]),kind="theorem")
  let edge = "∀ chunk : \{bs}, "+vars
  let queue = "CONS(chunk,cs)"
  let waiting = "stream_wait(\{queue},left,cap,p)"
  let count = "stream_count(left,cap,\{waiting},p)"
  let accepted = "stream_used(\{queue},\{waiting},n)"
  let next_chunk = "stream_queue(\{queue},\{waiting},n)"
  let _ = lemma("stream_accept_chunk",edge+"p <= cap && p <= LENGTH(left) → "+
    "!\{waiting} && \{count} == p && \{accepted} == chunk && \{next_chunk} == cs",
    seq([gz_gen,@tactics.disch_tac,@logic.split_conjs(),have("!((cap : Num) < (p : Num))",@int.asm_arith_tac),arw(pieces)]),kind="theorem")
  let _ = lemma("stream_retry_suffix",edge+"cap < p && cap <= LENGTH(left) && n <= LENGTH(chunk) → "+
    "\{waiting} && \{count} == cap && LENGTH(\{accepted}) == n && "+
    "\{next_chunk} == CONS(drop(n,chunk),cs)",
    seq([gz_gen,@tactics.disch_tac,@logic.split_conjs(),@simp.asm_simp_tac(ths(pieces+[thm("length_take")]))]),kind="theorem")
  let ty = "(\{bs},\{bs},Num)"
  def("stream_join","stream_join(x,y,(r : \{ty})) == (APPEND(x,FST(r)),APPEND(y,FST(SND(r))),SUC(SND(SND(r))))")
  let call = "cs,left,caps,u,v,i"
  let at_i = (s : String)=>s.replace_all(old="cap",new="caps(i)").replace_all(old=",p)",new=",v(i))").replace_all(old=",n)",new=",u(i))")
  let child = at_i(q)+","+at_i(remaining)+",caps,u,v,SUC(i)"
  prim("stream_drive",
    "stream_drive(0,\{call}) == ((NIL,NIL,0) : \{ty}) && "+
    "stream_drive(SUC(fuel),\{call}) == (if stream_done(cs,left,caps(i)) { (NIL,left,1) } "+
    "else { stream_join(\{at_i(used)},take(\{at_i(k)},left),stream_drive(fuel,\{child})) })")
  let pos = "(∀ j : Num, 0 < caps(j))"
  let goal = "∀ fuel : Num, "+stream_args+stream_schedule+
    "\{pos} && LENGTH(cs)+LENGTH(left) < fuel → "+
    "(∃ steps : Num, stream_drive(fuel,\{call}) == (stream_flat(cs),left,steps) && 0 < steps && steps <= fuel)"
  let cap = "(caps : \{sched_ty})"
  let u = "(u : \{sched_ty})"
  let v = "(v : \{sched_ty})"
  let i = "(i : Num)"
  let actual = [cs,left,"\{cap}(\{i})","\{u}(\{i})","\{v}(\{i})"]
  let typed = (s : String)=>s.replace_all(old="cs,",new="\{cs},").replace_all(old="left,",new="\{left},")
    .replace_all(old="caps(i)",new="\{cap}(\{i})").replace_all(old="u(i)",new="\{u}(\{i})").replace_all(old="v(i)",new="\{v}(\{i})")
  let later = [typed(at_i(q)),typed(at_i(remaining)),cap,u,v,"SUC(\{i})"]
  let next = seq([gz_strip,
    have("0 < \{cap}(\{i})",@tactics.first_assum(t=>@tactics.match_accept_tac(t))),
    fixed_fact("stream_step_progress",actual,arw([])),
    @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List(later.map(tm)),t))),
    @tactics.thenl(@tactics.ants_tac,@list.List([
      seq([arw([]),@int.asm_arith_tac]),
      seq([@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
        @tactics.exists_tac(tm("SUC((steps : Num))")),
        arw([thm("stream_join"),@pair.thm("PAIR_EQ"),@pair.thm("FST"),@pair.thm("SND")]),
        @tactics.first_x_assum(t=>if @logic.head_name(@kernel.concl(t))=="stream_enc_inv" {
          @tactics.mp_tac(t) } else { @tactics.no_tac }),
        rw([thm("stream_enc_inv")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
        @tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([
          @tactics.first_assum(t=>@tactics.accept_tac(@equal.gsym(t))),@int.asm_arith_tac,
        ]))]),
    ]))])
  let _ = lemma("stream_driver_termination",goal,
    @tactics.thenl(@nums.induct_tac,@list.List([
      seq([gz_gen,rw([arith("∀ n : Num, !(n < 0)")])]),
      @tactics.thenl(seq([gz_gen,@simp.once_rewrite_tac(ths([thm("stream_drive")])),@class.cond_cases_tac]),
        @list.List([
          seq([@tactics.first_x_assum(t=>@tactics.mp_tac(t)),rw([thm("stream_done")]),gz_strip,
            @tactics.exists_tac(tm("1")),arw([thm("stream_flat")]),@int.arith_tac]),
          next,
        ])),
    ])),kind="theorem",doc="Every positive capacity schedule terminates within one call per chunk, one per wire byte and one final call. Empty chunks also count.")
}

// At a return the loop has delivered x and y, including the part of
// the current command that fits. Phase is still a local until report.

///|
fn sd_publish_answer() -> Unit raise {
  let xs = sd_xs
  let phase = word("phase")
  let status = word("status")
  let t = "(t : StreamDecState)"
  let saved = "sd_write(\{xs},12,\{phase})"
  let next = sd_publish(xs, "phase", "status")
  let ts = "v,chunk,size,last,val(status),x,y,t"
  let exit = "((val(status) == 0 && val(phase) == 10 && dec_complete(t)) || " +
    "(val(status) == 4294967295 && val(phase) == 11 && ((last && x == chunk && dec_reject(t,NIL)) || (∀ z : \{bs}, dec_reject(t,z)))) || " +
    "(((val(status) == 1 && !last && x == chunk) || (val(status) == 2 && LENGTH(y) == size)) && " +
    "2 <= val(phase) && val(phase) <= 9 && (∃ dict0 : \{bs}, ∃ c : \{bs}, ∃ out : \{bs}, sd_residual(\{saved},t,dict0,c,out))))"
  let vars = "∀ xs : \{bs}, ∀ phase : Word[32], ∀ status : Word[32], ∀ v : StreamDecState, ∀ t : StreamDecState, " +
    "∀ chunk : \{bs}, ∀ size : Num, ∀ last : Bool, ∀ x : \{bs}, ∀ y : \{bs}, "
  let end_ = "sd_finish_step(\{xs},\{phase},\{word("status")},(v : StreamDecState),\{t},(chunk : \{bs}),(size : Num),(last : Bool),(x : \{bs}),(y : \{bs}))"
  def(
    "sd_finish_step",
    "\{end_} == (dec_update(v,x,y,t) && LENGTH(x) <= LENGTH(chunk) && take(LENGTH(x),chunk) == x && LENGTH(y) <= size && \{exit})",
  )
  let _ = lemma(
    "sd_finish_observation",
    vars +
    "\{end_} → dec_step(\{ts}) && 2 <= val(phase) && val(phase) <= 11 && " +
    "(val(status) == 0 → val(phase) == 10) && (val(status) == 4294967295 → val(phase) == 11)",
    seq([
      rw([thm("sd_finish_step"), thm("dec_step")]),
      strip,
      arw([]),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.first_assum(t => @tactics.match_accept_tac(t)),
    ]),
  )
  let _ = lemma(
    "sd_finish_live",
    vars +
    "\{end_} && 40960 <= LENGTH(xs) && sd_valid(\{next}) && (val(status) == 1 || val(status) == 2) → sd_rep(\{next},t)",
    seq([
      rw([thm("sd_finish_step")]),
      strip,
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.match_mp_tac(thm("sd_publish_residual")),
      sd_witness(["(dict0 : \{bs})", "(c : \{bs})", "(out : \{bs})"]),
      arw([]),
    ]),
  )
  let obs = [
    xs,
    phase,
    status,
    "(v : StreamDecState)",
    t,
    "(chunk : \{bs})",
    "(size : Num)",
    "(last : Bool)",
    "(x : \{bs})",
    "(y : \{bs})",
  ]
  let _ = lemma(
    "sd_publish_answer",
    vars +
    "∀ state : \{bs}, " +
    "\{end_} && 40960 <= LENGTH(xs) && LENGTH(xs) == LENGTH(state) && drop(40960,xs) == drop(40960,state) && " +
    "sd_valid(\{next}) && sd_at(xs,0) == LENGTH(x) && sd_at(xs,4) == LENGTH(y) && sd_at(xs,20) == (if last { 1 } else { 0 }) && " +
    "sd_at(xs,40) == MOD(sd_at(state,40)+LENGTH(y),4294967296) && sd_frame_same(state,xs) && " +
    "dec_hold(t) == sd_at(xs,48) && dec_width(t) == sd_at(xs,52) → " +
    "sd_raw_answer(sd_rep,state,v,chunk,size,last,val(status),\{next},x,y)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_finish_observation", obs, arw([])),
      sd_fact("sd_publish_image", [xs, phase, status], arw([])),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_frame_same")]))),
      @logic.split_conjs(),
      arw([thm("sd_raw_answer"), thm("sd_frame_same")]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.undisch_tac(tm(end_)),
            rw([thm("sd_finish_step")]),
            strip,
            arw([]),
          ]),
        ),
      ),
      @tactics.exists_tac(tm(t)),
      arw([]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.disch_tac,
      @tactics.match_mp_tac(at("sd_finish_live", obs)),
      arw([]),
    ]),
    kind="theorem",
  )
}

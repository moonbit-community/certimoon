// Publishing a suspended command uses the same accumulator for output
// pressure and non-final input starvation. Only the reason for stopping
// differs. The dictionary in the ABI may have changed on resumption.

///|
fn sd_account_exit() -> Unit raise {
  let xs = sd_xs
  let phase = word("phase")
  let status = word("status")
  let saved = "sd_write(\{xs},12,\{phase})"
  let next = sd_publish(xs, "phase", "status")
  let v = "(v : StreamDecState)"
  let t = "(t : StreamDecState)"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let chunk = "(chunk : \{bs})"
  let size = "(size : Num)"
  let last = "(last : Bool)"
  let seed = "(seed : \{bs})"
  let state = "(state : \{bs})"
  let hist = ["dict0", "c", "out"].map(z => "(\{z} : \{bs})")
  let vars = "∀ xs : \{bs}, ∀ phase : Word[32], ∀ status : Word[32], ∀ v : StreamDecState, ∀ t : StreamDecState, " +
    "∀ chunk : \{bs}, ∀ size : Num, ∀ last : Bool, ∀ x : \{bs}, ∀ y : \{bs}, " +
    "∀ dict0 : \{bs}, ∀ c : \{bs}, ∀ out : \{bs}, "
  let entry = "sd_account(\{saved},v,x,y,t,dict0,c,out) && 2 <= val(phase) && val(phase) <= 9 && " +
    "LENGTH(x) <= LENGTH(chunk) && take(LENGTH(x),chunk) == x && LENGTH(y) <= size && " +
    "((val(status) == 1 && !last && x == chunk) || (val(status) == 2 && LENGTH(y) == size))"
  let done = "sd_finish_step(xs,phase,status,v,t,chunk,size,last,x,y)"
  let args = [xs, phase, status, v, t, chunk, size, last, x, y]
  let _ = lemma(
    "sd_account_wait",
    vars + entry + " → " + done,
    seq([
      rw([thm("sd_account"), thm("sd_finish_step")]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([]),
      @tactics.disj2_tac,
      @tactics.disj2_tac,
      sd_witness(hist),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_account_answer",
    vars +
    "∀ state : \{bs}, ∀ seed : \{bs}, " +
    entry +
    " && " +
    "40960 <= LENGTH(xs) && LENGTH(xs) == LENGTH(state) && drop(40960,xs) == drop(40960,state) && " +
    "sd_valid(\{next}) && sd_at(xs,20) == (if last { 1 } else { 0 }) && " +
    "sd_at(xs,40) == MOD(sd_at(state,40)+LENGTH(y),4294967296) → " +
    "sd_answer(sd_rep,state,seed,v,chunk,size,last,val(status),\{next},x,y)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_account_wait", args + hist, arw([])),
      @tactics.match_mp_tac(at("sd_publish_answer", args + [state, seed])),
      arw([]),
      @tactics.undisch_tac(
        tm("sd_account(\{saved},\{v},\{x},\{y},\{t},\{hist.join(",")})"),
      ),
      seq(
        [0, 4, 48, 52].map(k => {
          sd_fact(
            "sd_write_other32",
            [xs, "12", phase, k.to_string()],
            @int.asm_arith_tac,
          )
        }),
      ),
      arw([thm("sd_account"), thm("sd_residual")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([]),
    ]),
    kind="theorem",
  )
}

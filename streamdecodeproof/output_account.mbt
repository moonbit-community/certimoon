// Pure observations shared by all three output passes. The two call
// counters are ordinary naturals. The stream-wide counter is modular.

///|
fn sd_output_account() -> Unit raise {
  let vars = "∀ state : \{bs}, ∀ v : StreamDecState, ∀ seed : \{bs}, ∀ c : \{bs}, ∀ out : \{bs}, ∀ x : \{bs}, ∀ y : \{bs}, ∀ t : StreamDecState, "
  let s = sd_state
  let v = "(v : StreamDecState)"
  let t = "(t : StreamDecState)"
  let seed = "(seed : \{bs})"
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let h = "(h : \{bs})"
  let part = "(part : \{bs})"
  let p = "(p : Num)"
  let phase = "(phase : Phase)"
  let next = "(next : \{bs})"
  let a = "(a : \{bs})"
  let b = "(b : \{bs})"
  let q = "(q : Num)"
  let w = "dec_width(\{t})"
  let os = "APPEND(\{out},\{b})"
  let cs = "APPEND(\{c},\{a})"
  let now = "sd_account(\{s},\{v},\{x},\{y},\{t},\{seed},\{c},\{out})"
  let _ = lemma(
    "sd_account_reader",
    vars +
    now +
    " → dec_exact(t,LENGTH(c)) && sd_at(state,52) == dec_width(t) && sd_at(state,48) == le_bits(c,dec_bits(t),dec_width(t)) && sd_at(state,40) == MOD(LENGTH(out),4294967296)",
    seq([
      rw([thm("sd_account"), thm("sd_residual")]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_mod_add",
    "∀ a : Num, ∀ b : Num, ∀ n : Num, MOD(MOD(a,n)+b,n) == MOD(a+b,n)",
    seq([
      gen,
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List(
            ["MOD((a : Num),(n : Num))", "(b : Num)", "(n : Num)"].map(tm),
          ),
          @arith.thm("MOD_ADD_MOD"),
        ),
      ),
      rw([@arith.thm("MOD_MOD_REFL")]),
      rw([@arith.thm("MOD_ADD_MOD")]),
      @tactics.disch_then(t => @tactics.accept_tac(@equal.sym(t))),
    ]),
  )
  let view = "sd_output_view(\{s},\{next},\{seed},\{out},\{a},\{b})"
  def(
    "sd_output_view",
    "\{view} == (sd_at(next,0) == sd_at(state,0)+LENGTH(a) && sd_at(next,4) == sd_at(state,4)+LENGTH(b) && " +
    "sd_at(next,40) == MOD(sd_at(state,40)+LENGTH(b),4294967296) && sd_at(next,44) == sd_at(state,44) && " +
    "sd_at(next,48) == sd_at(state,48) && sd_at(next,52) == sd_at(state,52) && sd_history(next,seed,\{os}))",
  )
  let u = "sd_checkpoint(\{t},\{c},\{out},\{a},\{b},\{q},\{w})"
  let args = [s, v, seed, c, out, x, y, t]
  let agree = "q == dec_bits(t)+8*LENGTH(a) && (a == NIL || dec_width(t) == 0)"
  let _ = lemma(
    "sd_account_output",
    vars +
    "∀ a : \{bs}, ∀ b : \{bs}, ∀ q : Num, ∀ next : \{bs}, ∀ h : \{bs}, ∀ part : \{bs}, ∀ p : Num, ∀ phase : Phase, " +
    "\{now} && \{view} && \{agree} && dec_demand(t,a,b) && sd_boundary(\{u},seed,sd_at(next,44),\{cs},\{os},h,p,phase) && " +
    "\{os} == APPEND(h,part) && sd_command(next,seed,\{cs},h,part,p,q,phase) → " +
    "sd_account(next,v,APPEND(x,a),APPEND(y,b),\{u},seed,\{cs},\{os})",
    seq([
      rw([thm("sd_output_view")]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_account_reader", args, arw([])),
      @tactics.undisch_tac(tm("dec_exact(\{t},LENGTH(\{c}))")),
      rw([thm("dec_exact")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.match_mp_tac(
        at("sd_account_extend", args + [a, b, q, w, next, h, part, p, phase]),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
      ),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([rw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac]),
          ),
          @logic.solve(
            seq([rw([@lists.thm("LENGTH_APPEND")]), arw([thm("sd_mod_add")])]),
          ),
          seq([
            arw([
              thm("le_bits"),
              @lists.thm("LENGTH"),
              @lists.thm("APPEND_NIL"),
              @arith.thm("ADD_CLAUSES"),
              @arith.thm("MULT_CLAUSES"),
            ]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let width = "(width : Num)"
  let checkpoint = "sd_checkpoint(\{t},\{c},\{out},\{a},\{b},\{q},\{width})"
  let _ = lemma(
    "sd_account_last",
    vars +
    "∀ a : \{bs}, ∀ b : \{bs}, ∀ q : Num, ∀ width : Num, " +
    "\{now} && dec_demand(t,a,b) && q+width == 8*LENGTH(\{cs}) && width < 8 && LENGTH(\{os}) <= 258*q → " +
    "dec_update(v,APPEND(x,a),APPEND(y,b),\{checkpoint})",
    seq([
      rw([thm("sd_account"), thm("sd_residual")]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact(
        "sd_checkpoint_update",
        [t, c, out, a, b, q, width],
        seq([
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first_assum(u => @tactics.accept_tac(u)),
        ]),
      ),
      @tactics.match_mp_tac(
        at("sd_update_compose", [v, x, y, t, a, b, checkpoint]),
      ),
      @tactics.conj_tac,
      @tactics.first_assum(u => @tactics.accept_tac(u)),
    ]),
    kind="theorem",
  )
}

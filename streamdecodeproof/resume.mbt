// Project the command-boundary semantics back to the call's continuation.
// The projection is valid for every capacity and every future suffix,
// including unsuccessful decodes that expose no output at all.

///|
let sd_result_fn = "(\{bs},Num) -> DecodeResult"

///|
fn sd_resumption_rules() -> Unit raise {
  let l = @lists.thm
  let r = "(r : DecodeResult)"
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let v = "(v : StreamDecState)"
  let f = "(f : \{sd_result_fn})"
  let z = "(z : \{bs})"
  let cap = "(cap : Num)"
  let pair = "∀ x : \{bs}, ∀ y : \{bs}, "
  let bytes = "∀ c : \{bs}, ∀ out : \{bs}, "
  let _ = lemma(
    "sd_cut_after_lift",
    "∀ r : DecodeResult, " +
    pair +
    "dec_cut(dec_lift(r,x,y),x,y) == r && dec_can_split(dec_lift(r,x,y),x,y)",
    seq([
      gen,
      @tactics.struct_cases_tac(
        @bool.spec(tm(r), @ind_types.cases("decodeResult")),
      ),
      rw([
        thm("dec_cut"),
        thm("dec_lift"),
        thm("dec_can_split"),
        thm("store_slice"),
        l("LENGTH_APPEND"),
        arith("∀ a : Num, ∀ b : Num, a+b-a == b"),
      ]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_lift_cancel",
    "∀ r : DecodeResult, ∀ s : DecodeResult, " +
    bytes +
    "dec_lift(r,c,out) == dec_lift(s,c,out) → r == s",
    seq([
      strip,
      @tactics.pop_assum(t => {
        @tactics.mp_tac(
          @equal.ap_term(tm("(u : DecodeResult) => dec_cut(u,\{c},\{out})"), t),
        )
      }),
      @logic.beta_goal(),
      rw([thm("sd_cut_after_lift")]),
    ]),
  )
  let env = "∀ v : StreamDecState, " + pair + "∀ f : \{sd_result_fn}, "
  let factor = "sd_factor(\{v},\{x},\{y},\{f})"
  def(
    "sd_factor",
    "\{factor} == (∀ z : \{bs}, ∀ cap : Num, dec_resume(v,APPEND(x,z),LENGTH(y)+cap) == dec_lift(f(z,cap),x,y))",
  )
  let _ = lemma(
    "sd_factor_demand",
    env + "\{factor} → dec_demand(v,x,y)",
    seq([
      rw([thm("sd_factor"), thm("dec_demand")]),
      gen,
      @tactics.disch_tac,
      arw([thm("sd_cut_after_lift")]),
    ]),
  )
  let more = "∀ q : Num, ∀ hold : Num, ∀ width : Num, ∀ credit : Num, "
  let t = "dec_next(v,x,y,q,hold,width,credit)"
  let _ = lemma(
    "sd_factor_resume",
    env +
    more +
    "\{factor} → (∀ z : \{bs}, ∀ cap : Num, dec_resume(\{t},z,cap) == f(z,cap))",
    seq([
      rw([thm("sd_factor")]),
      gen,
      @tactics.disch_tac,
      arw([thm("dec_next"), thm("dec_resume"), thm("sd_cut_after_lift")]),
    ]),
    kind="theorem",
  )
  let seed = "(seed : \{bs})"
  let win = "(win : Num)"
  let h = "(h : \{bs})"
  let p = "(p : Num)"
  let ph = "(phase : Phase)"
  let walk = "sd_walk(\{seed},\{win},\{c},\{out},\{h},\{p},\{ph},\{z},\{cap})"
  def(
    "sd_walk",
    "\{walk} == finish_flate(seed_walk(1+(8*LENGTH(APPEND(c,z))-p),seed,SOME(LENGTH(out)+cap),win,APPEND(c,z),ZState(p,REVERSE(h),phase)))",
  )
  let header = "∀ seed : \{bs}, ∀ win : Num, " +
    bytes +
    "∀ h : \{bs}, ∀ p : Num, ∀ phase : Phase, "
  let boundary = "sd_boundary(v,seed,win,c,out,h,p,phase)"
  let _ = lemma(
    "sd_walk_boundary",
    header +
    "∀ v : StreamDecState, \{boundary} → (∀ z : \{bs}, ∀ cap : Num, \{walk} == dec_lift(dec_resume(v,z,cap),c,out))",
    seq([
      rw([thm("sd_walk"), thm("sd_boundary")]),
      gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      arw([]),
    ]),
  )
  let extended = "sd_walk(seed,win,APPEND(c,x),APPEND(out,y),h,p,phase,z,cap)"
  let claim = "∀ z : \{bs}, ∀ cap : Num, \{extended} == dec_lift(f(z,cap),APPEND(c,x),APPEND(out,y))"
  let _ = lemma(
    "sd_boundary_factor",
    header + env + "\{boundary} && (\{claim}) → \{factor}",
    seq([
      gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      rw([thm("sd_factor")]),
      gen,
      @tactics.match_mp_tac(
        at("sd_lift_cancel", [
          "dec_resume(\{v},APPEND(\{x},\{z}),LENGTH(\{y})+\{cap})",
          "dec_lift(\{f}(\{z},\{cap}),\{x},\{y})",
          c,
          out,
        ]),
      ),
      @tactics.mp_tac(at("sd_walk_boundary", [seed, win, c, out, h, p, ph, v])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          arw([]),
          @tactics.disch_then(u => {
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([tm("APPEND(\{x},\{z})"), tm("LENGTH(\{y})+\{cap}")]),
                u,
              ),
            )
          }),
        ]),
      ),
      @tactics.first_assum(u => {
        @tactics.mp_tac(@bool.ispecl(@list.List([tm(z), tm(cap)]), u))
      }),
      rw([
        thm("sd_walk"),
        thm("dec_lift_compose"),
        l("LENGTH_APPEND"),
        l("APPEND_ASSOC"),
        @arith.thm("ADD_ASSOC"),
      ]),
      @tactics.disch_tac,
      arw([]),
      @tactics.disch_then(t => @tactics.accept_tac(@equal.sym(t))),
    ]),
    kind="theorem",
  )
}

///|
/// An extension can stop within the same command, or commit it and
/// move to another boundary. Truncation only needs rejection on NIL.
fn sd_boundary_rules() -> Unit raise {
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let v = "(v : StreamDecState)"
  let seed = "(seed : \{bs})"
  let win = "(win : Num)"
  let h = "(h : \{bs})"
  let p = "(p : Num)"
  let ph = "(phase : Phase)"
  let old = [seed, win, c, out, h, p, ph, v]
  let env = "∀ seed : \{bs}, ∀ win : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ h : \{bs}, ∀ p : Num, ∀ phase : Phase, ∀ v : StreamDecState, "
  let more = "∀ x : \{bs}, ∀ y : \{bs}, ∀ q : Num, ∀ hold : Num, ∀ width : Num, ∀ credit : Num, "
  let args = ["(q : Num)", "(hold : Num)", "(width : Num)", "(credit : Num)"]
  let t = "dec_next(\{v},\{x},\{y},\{args.join(",")})"
  let cs = "APPEND(\{c},\{x})"
  let ys = "APPEND(\{out},\{y})"
  let boundary = "sd_boundary(v,seed,win,c,out,h,p,phase)"
  let walk = "sd_walk(\{seed},\{win},\{cs},\{ys},\{h},\{p},\{ph},z,cap)"
  let next = "sd_walk(\{seed},\{win},\{cs},\{ys},(h1 : \{bs}),(p1 : Num),(ph1 : Phase),z,cap)"
  let all = "∀ z : \{bs}, ∀ cap : Num, "
  let transfer = (result : String, premise : @tactics.Tactic) => {
    let f = "(z : \{bs}) => (cap : Num) => \{result}"
    let factor = normal(at("sd_boundary_factor", old + [x, y, f]))
    let demand = normal(at("sd_factor_demand", [v, x, y, f]))
    let cont = normal(at("sd_factor_resume", [v, x, y, f] + args))
    seq([
      @tactics.mp_tac(factor),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          @tactics.thenl(@tactics.conj_tac, @list.List([arw([]), premise])),
          @tactics.disch_then(u => {
            seq([
              @tactics.assume_tac(@bool.mp(demand, u)),
              @tactics.assume_tac(@bool.mp(cont, u)),
            ])
          }),
        ]),
      ),
    ])
  }
  for ok in [true, false] {
    let value = if ok { "Ok(\{ys},LENGTH(\{cs}))" } else { "Invalid" }
    let after = if ok {
      "dec_complete(\{t})"
    } else {
      "(∀ z : \{bs}, dec_reject(\{t},z))"
    }
    let reply = if ok { "Ok(NIL,0)" } else { "Invalid" }
    let _ = lemma(
      if ok {
        "sd_boundary_done"
      } else {
        "sd_boundary_invalid"
      },
      env +
      more +
      "\{boundary} && (\{all}\{walk} == \{value}) → dec_demand(v,x,y) && \{after}",
      seq([
        gen,
        @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
        transfer(
          reply,
          arw([
            thm("dec_lift"),
            @lists.thm("APPEND_NIL"),
            @arith.thm("ADD_CLAUSES"),
          ]),
        ),
        arw([thm("dec_complete"), thm("dec_reject")]),
      ]),
      kind="theorem",
    )
  }
  let _ = lemma(
    "sd_boundary_eof",
    env +
    "\{boundary} && (∀ cap : Num, sd_walk(seed,win,c,out,h,p,phase,NIL,cap) == Invalid) → dec_reject(v,NIL)",
    seq([
      gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      rw([thm("dec_reject")]),
      @tactics.x_gen_tac(tm("(lim : Num)")),
      @tactics.match_mp_tac(
        at("sd_lift_cancel", [
          "dec_resume(\{v},NIL,(lim : Num))",
          "Invalid",
          c,
          out,
        ]),
      ),
      @tactics.mp_tac(at("sd_walk_boundary", old)),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          arw([]),
          @tactics.disch_then(u => {
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([tm("(NIL : \{bs})"), tm("(lim : Num)")]),
                u,
              ),
            )
          }),
        ]),
      ),
      arw([thm("dec_lift")]),
      @tactics.disch_then(t => @tactics.accept_tac(@equal.sym(t))),
    ]),
    kind="theorem",
  )
  let both = "\{all}\{walk} == \{next} && dec_can_split(\{next},\{cs},\{ys})"
  let _ = lemma(
    "sd_boundary_extend",
    env +
    more +
    "∀ h1 : \{bs}, ∀ p1 : Num, ∀ ph1 : Phase, " +
    "\{boundary} && p1 <= q && LENGTH(h1) <= 258*p1 && (\{both}) → dec_demand(v,x,y) && sd_boundary(\{t},seed,win,\{cs},\{ys},h1,p1,ph1)",
    seq([
      gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      transfer(
        "dec_cut(\{next},\{cs},\{ys})",
        seq([
          gen,
          @tactics.first_assum(u => {
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([tm("(z : \{bs})"), tm("(cap : Num)")]),
                u,
              ),
            )
          }),
          @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
          @simp.asm_simp_tac(ths([thm("dec_lift_cut")])),
        ]),
      ),
      arw([thm("sd_boundary")]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          arw([thm("dec_next"), thm("dec_bits")]),
          seq([
            gen,
            @tactics.undisch_tac(tm(both)),
            @tactics.disch_then(u => {
              @tactics.mp_tac(
                @bool.ispecl(
                  @list.List([tm("(z : \{bs})"), tm("(cap : Num)")]),
                  u,
                ),
              )
            }),
            @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
            @simp.asm_simp_tac(ths([thm("dec_lift_cut")])),
            rw([thm("sd_walk")]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

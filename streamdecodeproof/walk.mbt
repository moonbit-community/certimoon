// The one-shot walk recalculates its fuel at a command boundary. A
// successful command consumes at least one bit, so carrying the old
// remaining fuel or recomputing the bound gives the same result.

///|
fn sd_walk_rules() -> Unit raise {
  let env = "∀ seed : \{bs}, ∀ limit : Option[Num], ∀ window : Num, ∀ input : \{bs}, ∀ s : ZState, "
  let call = "seed,limit,window,input,s"
  let fuel = "8*LENGTH(input)-cursor(s)"
  let _ = lemma(
    "sd_seed_walk_spare",
    "∀ n : Num, " +
    env +
    "∀ k : Num, " +
    "\{fuel} < n → seed_walk(n+k,\{call}) == seed_walk(n,\{call})",
    seq([
      @nums.induct_tac,
      rw([
        @arith.thm("ADD_CLAUSES"),
        thm("seed_walk"),
        arith("∀ x : Num, !(x < 0)"),
      ]),
      gen,
      @tactics.disch_tac,
      rw([thm("seed_step"), thm("commit_command")]),
      @tactics.repeat_tac(
        seq([@class.cond_cases_tac, arw([thm("resume_walk")])]),
      ),
      @tactics.first_x_assum(@tactics.match_mp_tac),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("advances")]))),
      @logic.split_conjs(),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let seed = "(seed : \{bs})"
  let limit = "(limit : Option[Num])"
  let window = "(window : Num)"
  let input = "(input : \{bs})"
  let s = "(s : ZState)"
  let t = "(t : ZState)"
  let m = "8*LENGTH(\{input})-cursor(\{t})"
  let n = "8*LENGTH(\{input})-cursor(\{s})"
  let next = "seed_walk(1+(\{m}),seed,limit,window,input,t)"
  let step = "seed_step(seed,limit,window,input,s)"
  let _ = lemma(
    "sd_seed_walk_next",
    env +
    "∀ t : ZState, " +
    "\{step} == Next(t) → seed_walk(1+(\{fuel}),\{call}) == \{next}",
    seq([
      strip,
      @tactics.undisch_tac(
        tm("seed_step(\{seed},\{limit},\{window},\{input},\{s}) == Next(\{t})"),
      ),
      rw([thm("seed_step"), thm("commit_command")]),
      @tactics.repeat_tac(
        seq([
          @class.cond_cases_tac,
          arw([
            @ind_types.distinctness("stepResult"),
            @equal.gsym(@ind_types.distinctness("stepResult")),
          ]),
        ]),
      ),
      rw([@ind_types.injectivity("stepResult")]),
      @tactics.disch_tac,
      @logic.have("advances(\{input},\{s},\{t})", @meson.asm_meson_tac(ths([]))),
      @tactics.pop_assum(u => {
        @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("advances")]))(u))
      }),
      @logic.have("1+(\{m})+(\{n}-(1+(\{m}))) == \{n}", @int.asm_arith_tac),
      @tactics.mp_tac(
        at("sd_seed_walk_spare", [
          "1+(\{m})",
          seed,
          limit,
          window,
          input,
          t,
          "\{n}-(1+(\{m}))",
        ]),
      ),
      @tactics.thenl(@tactics.ants_tac, @list.List([@int.arith_tac, arw([])])),
      rw([arith("∀ x : Num, 1+x == SUC(x)"), thm("seed_walk")]),
      arw([thm("seed_step"), thm("commit_command"), thm("resume_walk")]),
    ]),
    kind="theorem",
  )
}

///|
fn sd_walk_step() -> Unit raise {
  let seed = "(seed : \{bs})"
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let h = "(h : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let z = "(z : \{bs})"
  let old = "ZState(\{p},REVERSE(\{h}),(phase : Phase))"
  let next = "ZState(\{q},REVERSE(\{out}),(ph1 : Phase))"
  let input = "APPEND(\{c},\{z})"
  let limit = "SOME(LENGTH(\{out})+(cap : Num))"
  let win = "(win : Num)"
  let call = "seed_command(\{seed},\{win},\{input},\{old})"
  let run = "sd_walk(seed,win,c,out,h,p,phase,z,cap)"
  let env = "∀ seed : \{bs}, ∀ win : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ h : \{bs}, ∀ p : Num, ∀ phase : Phase, ∀ z : \{bs}, ∀ cap : Num, "
  let args = [seed, limit, win, input, old]
  let rules = [
    thm("seed_step"),
    thm("commit_command"),
    thm("advances"),
    thm("within_limit"),
    thm("produced"),
    thm("cursor"),
    thm("history"),
    @pair.thm("FST"),
    @pair.thm("SND"),
    @lists.thm("REVERSE_REVERSE"),
    @lists.thm("LENGTH_REVERSE"),
  ]
  let walk = [
    thm("sd_walk"),
    arith("∀ i : Num, 1+i == SUC(i)"),
    thm("seed_walk"),
    thm("resume_walk"),
    thm("finish_flate"),
  ]
  let _ = lemma(
    "sd_walk_bad",
    env + "\{call} == bad_command → \{run} == Invalid",
    seq([
      strip,
      arw(
        rules +
        walk +
        [
          thm("bad_command"),
          thm("initial_state"),
          arith("∀ j : Num, !(j < 0)"),
        ],
      ),
    ]),
    kind="theorem",
  )
  let checks = "p < q && q <= 8*LENGTH(c) && 8*LENGTH(c) <= q+7 && LENGTH(h) <= LENGTH(out)"
  let _ = lemma(
    "sd_walk_commit",
    env +
    "∀ q : Num, ∀ ph1 : Phase, ∀ stop : Bool, " +
    "\{checks} && \{call} == (stop,\{next}) → " +
    "\{run} == (if stop { Ok(out,LENGTH(c)) } else { sd_walk(seed,win,c,out,out,q,ph1,z,cap) })",
    seq([
      strip,
      @logic.have(
        "\{q} <= 8*LENGTH(\{input}) && LENGTH(\{out}) <= LENGTH(out)+(cap : Num) && DIV(q+7,8) == LENGTH(c)",
        seq([
          @tactics.mp_tac(at("align_byte_bounds", [q])),
          rw([thm("align_byte"), @lists.thm("LENGTH_APPEND")]),
          @int.asm_arith_tac,
        ]),
      ),
      @logic.split_conjs(),
      @class.asm_cases_tac(tm("(stop : Bool)")),
      @tactics.first(
        @list.List([
          @logic.solve(arw(walk + rules)),
          seq([
            @tactics.mp_tac(at("sd_seed_walk_next", args + [next])),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                arw(rules),
                seq([
                  rw([thm("cursor")]),
                  @tactics.disch_tac,
                  arw([thm("sd_walk")]),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
fn sd_command_step() -> Unit raise {
  let bytes = ["seed", "c", "out", "h", "x", "y"].map(a => "(\{a} : \{bs})")
  let (seed, c, out, h, x, y) = (
    bytes[0],
    bytes[1],
    bytes[2],
    bytes[3],
    bytes[4],
    bytes[5],
  )
  let v = "(v : StreamDecState)"
  let p = "(p : Num)"
  let phase = "(phase : Phase)"
  let next = "(ph1 : Phase)"
  let stop = "(stop : Bool)"
  let q = "(q : Num)"
  let z = "(z : \{bs})"
  let cap = "(cap : Num)"
  let win = "(win : Num)"
  let env = "∀ seed : \{bs}, ∀ win : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ h : \{bs}, ∀ p : Num, ∀ phase : Phase, ∀ v : StreamDecState, " +
    "∀ x : \{bs}, ∀ y : \{bs}, ∀ q : Num, ∀ hold : Num, ∀ width : Num, ∀ credit : Num, "
  let regs = [q, "(hold : Num)", "(width : Num)", "(credit : Num)"]
  let t = "dec_next(\{v},\{x},\{y},\{regs.join(",")})"
  let cs = "APPEND(\{c},\{x})"
  let ys = "APPEND(\{out},\{y})"
  let args = [seed, win, c, out, h, p, phase, v, x, y] + regs
  let step = [seed, win, cs, ys, h, p, phase, z, cap]
  let boundary = "sd_boundary(v,seed,win,c,out,h,p,phase)"
  let call = "seed_command(\{seed},\{win},APPEND(\{cs},z),ZState(\{p},REVERSE(\{h}),\{phase}))"
  let _ = lemma(
    "sd_command_invalid",
    env +
    "\{boundary} && (∀ z : \{bs}, \{call} == bad_command) → dec_demand(v,x,y) && (∀ z : \{bs}, dec_reject(\{t},z))",
    seq([
      gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      @tactics.match_mp_tac(at("sd_boundary_invalid", args)),
      arw([]),
      gen,
      @tactics.match_mp_tac(at("sd_walk_bad", step)),
      arw([]),
    ]),
    kind="theorem",
  )
  let cmd = "(\{stop},ZState(\{q},REVERSE(\{ys}),\{next}))"
  let result = "(if stop { dec_complete(\{t}) } else { sd_boundary(\{t},seed,win,\{cs},\{ys},\{ys},q,ph1) })"
  let _ = lemma(
    "sd_command_commit",
    env +
    "∀ ph1 : Phase, ∀ stop : Bool, " +
    "\{boundary} && p < q && q <= 8*LENGTH(\{cs}) && 8*LENGTH(\{cs}) <= q+7 && LENGTH(h) <= LENGTH(\{ys}) && " +
    "LENGTH(\{ys}) <= 258*q && (∀ z : \{bs}, \{call} == \{cmd}) → dec_demand(v,x,y) && \{result}",
    seq([
      gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      @tactics.thenl(
        @class.asm_cases_tac(tm(stop)),
        @list.List([
          seq([
            arw([]),
            @tactics.match_mp_tac(at("sd_boundary_done", args)),
            arw([]),
            gen,
            @tactics.mp_tac(at("sd_walk_commit", step + [q, next, stop])),
            arw([]),
          ]),
          seq([
            arw([]),
            @tactics.match_mp_tac(
              at("sd_boundary_extend", args + [ys, q, next]),
            ),
            arw([@arith.thm("LE_REFL")]),
            gen,
            sd_fact("sd_walk_split", [seed, win, cs, ys, q, next], arw([])),
            @tactics.mp_tac(at("sd_walk_commit", step + [q, next, stop])),
            arw([]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

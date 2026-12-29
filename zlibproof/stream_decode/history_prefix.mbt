// A command may append bytes but cannot change any byte already
// delivered. Use forward byte indices even though history is newest first.

///|
fn sd_history_prefix() -> Unit raise {
  let l = @lists.thm
  let h = "(h : \{bs})"
  let k = "(k : \{bs})"
  let i = "(i : Num)"
  let x = "(x : Word[8])"
  let pair = "∀ h : \{bs}, ∀ k : \{bs}, "
  def(
    "sd_preserves",
    "sd_preserves(\{h},\{k}) == (LENGTH(h) <= LENGTH(k) && (∀ i : Num, i < LENGTH(h) → EL(i,REVERSE(k)) == EL(i,REVERSE(h))))",
  )
  let _ = lemma(
    "sd_preserves_refl",
    "∀ h : \{bs}, sd_preserves(h,h)",
    rw([thm("sd_preserves"), @arith.thm("LE_REFL")]),
  )
  let _ = lemma(
    "sd_preserves_trans",
    pair +
    "∀ v : \{bs}, sd_preserves(h,k) && sd_preserves(k,v) → sd_preserves(h,v)",
    seq([
      rw([thm("sd_preserves")]),
      strip,
      @tactics.first(
        @list.List([
          @logic.solve(@int.asm_arith_tac),
          seq([
            @logic.have("\{i} < LENGTH(\{k})", @int.asm_arith_tac),
            @simp.asm_simp_tac(ths([])),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_preserves_cons",
    "∀ h : \{bs}, ∀ x : Word[8], sd_preserves(h,CONS(x,h))",
    seq([
      rw([
        thm("sd_preserves"),
        l("LENGTH"),
        l("REVERSE"),
        l("EL_APPEND"),
        l("LENGTH_REVERSE"),
      ]),
      strip,
      arw([]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_preserves_tail",
    pair + "∀ x : Word[8], sd_preserves(CONS(x,h),k) → sd_preserves(h,k)",
    seq([
      strip,
      @tactics.match_mp_tac(at("sd_preserves_trans", [h, "CONS(\{x},\{h})", k])),
      arw([thm("sd_preserves_cons")]),
    ]),
  )
  for
    (name, vars, rhs, rules) in [
      (
        "match",
        "∀ d : Num, ∀ h : \{bs}, ∀ seed : \{bs}, ",
        "seed_copy(n,d,h,seed)",
        ["seed_copy_step", "copy_one"],
      ),
      (
        "stored",
        "∀ input : \{bs}, ∀ i : Num, ∀ h : \{bs}, ",
        "stored_bytes(n,input,i,h)",
        ["stored_bytes"],
      ),
    ] {
    let _ = lemma(
      "sd_preserves_" + name,
      "∀ n : Num, " + vars + "sd_preserves(h,\{rhs})",
      seq([
        @nums.induct_tac,
        rw(rules.map(thm) + [thm("sd_preserves_refl")]),
        gen,
        @tactics.first_assum(u => {
          let (vars, body) = @basics.strip_forall(@kernel.concl(u))
          let target = parts(body)
          let next = parts(target[1]).mapi((j, t) => {
            if @basics.aconv(t, tm(h)) {
              if name == "match" {
                tm(
                  "CONS(EL((d : Num)-1,APPEND(\{h},REVERSE((seed : \{bs})))),h)",
                )
              } else {
                tm("CONS(EL(\{i},(input : \{bs})),\{h})")
              }
            } else if name == "stored" && j == 2 {
              tm("\{i}+1")
            } else {
              t
            }
          })
          assert_eq(vars.length(), 3)
          let ih = @bool.ispecl(@list.List(next[1:].to_owned()), u)
          @tactics.accept_tac(@drule.match_mp(thm("sd_preserves_tail"))(ih))
        }),
      ]),
    )
  }
  let _ = lemma(
    "sd_preserves_take",
    pair + "sd_preserves(h,k) → take(LENGTH(h),REVERSE(k)) == REVERSE(h)",
    seq([
      rw([thm("sd_preserves")]),
      strip,
      @simp.pure_once_rewrite_tac(ths([l("LIST_EQ")])),
      @simp.asm_simp_tac(ths([thm("length_take"), l("LENGTH_REVERSE")])),
      gen,
      @tactics.disch_tac,
      @simp.asm_simp_tac(ths([thm("el_take"), l("LENGTH_REVERSE")])),
    ]),
  )
}

///|
fn sd_keeps_rules() -> Unit raise {
  def(
    "sd_keeps",
    "sd_keeps((h : \{bs}),(cmd : (Bool,ZState))) == (cursor(SND(cmd)) == 0 || sd_preserves(h,history(SND(cmd))))",
  )
  let base = "∀ h : \{bs}, "
  let common = "∀ seed : \{bs}, ∀ window : Num, ∀ input : \{bs}, "
  let state = base + "∀ last : Bool, ∀ q : Num, ∀ ph : Phase, "
  let match_ = common + base + "∀ ph : Phase, ∀ q : Num, ∀ n : Num, "
  let simple = [
      "sd_keeps", "bad_command", "initial_state", "cursor", "history", "sd_preserves_refl",
      "sd_preserves_cons", "sd_preserves_match", "sd_preserves_stored",
    ].map(thm) +
    [@pair.thm("SND")]
  let lemmas = []
  for
    (name, vars, call) in [
      ("bad", base, "bad_command"),
      ("unchanged", state, "(last,ZState(q,h,ph))"),
      ("literal", state + "∀ x : Word[8], ", "(last,ZState(q,CONS(x,h),ph))"),
      (
        "match",
        match_ + "∀ d : Num, ",
        "(false,ZState(q,seed_copy(n,d,h,seed),ph))",
      ),
      (
        "stored",
        state + "∀ n : Num, ∀ input : \{bs}, ∀ j : Num, ",
        "(last,ZState(q,stored_bytes(n,input,j,h),ph))",
      ),
    ] {
    lemmas.push(
      lemma("sd_keeps_" + name, vars + "sd_keeps(h,\{call})", rw(simple)),
    )
  }
  let run = "∀ tok : (Num,Num), "
  let token = "∀ last : Bool, ∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, "
  for
    (name, vars, args) in [
      ("match_command", match_ + "∀ d : Num, ", "seed,window,h,ph,q,n,d"),
      ("distance_command", match_ + run, "seed,window,input,h,ph,n,tok"),
      (
        "length_command",
        match_ + "∀ dd : \{sd_ns}, ∀ i : Num, ",
        "seed,window,input,q,h,ph,dd,i",
      ),
      (
        "token_command",
        common + base + token + run,
        "seed,window,input,h,last,ll,dd,tok",
      ),
      (
        "stored_command",
        state + "∀ input : \{bs}, ∀ n : Num, ",
        "input,q,h,last,n",
      ),
      (
        "dynamic_command",
        base + "∀ last : Bool, ∀ trees : (Num,\{sd_ns},\{sd_ns}), ",
        "h,last,trees",
      ),
      (
        "block_command",
        state + "∀ input : \{bs}, ∀ tag : Num, ",
        "input,q,h,last,tag",
      ),
    ] {
    lemmas.push(
      lemma(
        "sd_keeps_" + name,
        vars + "sd_keeps(h,\{name}(\{args}))",
        seq([
          gen,
          rw([thm(name)] + lemmas),
          @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(lemmas)])),
        ]),
      ),
    )
  }
  let phase = lemma(
    "sd_keeps_phase_command",
    common +
    base +
    "∀ p : Num, ∀ ph : Phase, sd_keeps(h,phase_command(ph,seed,window,input,p,h))",
    seq([
      gen,
      @tactics.struct_cases_tac(
        @bool.spec(tm("(ph : Phase)"), @ind_types.cases("phase")),
      ),
      rw([thm("phase_command")] + lemmas),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(lemmas)])),
    ]),
  )
  let cmd = "SND(seed_command(seed,window,input,s))"
  let _ = lemma(
    "sd_keeps_command",
    common +
    "∀ s : ZState, advances(input,s,\{cmd}) → sd_preserves(history(s),history(\{cmd}))",
    seq([
      gen,
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List(
            [
              "(seed : \{bs})",
              "(window : Num)",
              "(input : \{bs})",
              "history((s : ZState))",
              "cursor((s : ZState))",
              "zphase((s : ZState))",
            ].map(tm),
          ),
          phase,
        ),
      ),
      rw([thm("sd_keeps"), thm("seed_command"), thm("advances")]),
      strip,
      arw([]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
}

///|
fn sd_walk_prefix() -> Unit raise {
  let seed = "(seed : \{bs})"
  let window = "(window : Num)"
  let input = "(input : \{bs})"
  let state = "(s : ZState)"
  let after = "SND(seed_command(\{seed},\{window},\{input},\{state}))"
  let env = "∀ n : Num, ∀ seed : \{bs}, ∀ limit : Option[Num], ∀ window : Num, ∀ input : \{bs}, ∀ s : ZState, "
  let neq = @ind_types.distinctness("decodeResult")
  let rules = [
    neq,
    @equal.gsym(neq),
    @ind_types.injectivity("decodeResult"),
    thm("resume_walk"),
  ]
  let _ = lemma(
    "sd_seed_success",
    env +
    "∀ out : \{bs}, ∀ k : Num, " +
    "seed_walk(n,seed,limit,window,input,s) == Ok(out,k) → cursor(s) < k && sd_preserves(history(s),REVERSE(out))",
    seq([
      @nums.induct_tac,
      rw([thm("seed_walk")] + rules),
      gen,
      rw([thm("seed_step"), thm("commit_command")]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(rules)])),
      sd_fact("sd_keeps_command", [seed, window, input, state], arw([])),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("advances")]))),
      @logic.split_conjs(),
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([@logic.subst_vars(), arw([@lists.thm("REVERSE_REVERSE")])]),
          ),
          seq([
            @tactics.first_x_assum(ih => {
              @tactics.first_assum(h => @tactics.mp_tac(@drule.match_mp(ih)(h)))
            }),
            @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @int.asm_arith_tac,
                seq([
                  @tactics.match_mp_tac(
                    at("sd_preserves_trans", [
                      "history(\{state})",
                      "history(\{after})",
                      "REVERSE((out : \{bs}))",
                    ]),
                  ),
                  arw([]),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let c = "(c : \{bs})"
  let h = "(h : \{bs})"
  let v = "(v : DecodeResult)"
  let _ = lemma(
    "sd_split_success",
    "∀ c : \{bs}, ∀ h : \{bs}, ∀ v : DecodeResult, " +
    "(∀ out : \{bs}, ∀ k : Num, v == Ok(out,k) → 8*LENGTH(c) <= k+7 && sd_preserves(h,REVERSE(out))) → dec_can_split(finish_flate(v),c,REVERSE(h))",
    seq([
      gen,
      @tactics.struct_cases_tac(
        @bool.spec(tm(v), @ind_types.cases("decodeResult")),
      ),
      rw(
        [
          thm("finish_flate"),
          thm("dec_can_split"),
          @lists.thm("LENGTH_REVERSE"),
        ] +
        rules,
      ),
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      @tactics.first_assum(u => {
        @tactics.mp_tac(
          @bool.ispecl(@list.List([tm("(a0 : \{bs})"), tm("(a1 : Num)")]), u),
        )
      }),
      rw([]),
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      sd_fact("sd_preserves_take", [h, "REVERSE((a0 : \{bs}))"], arw([])),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(
          ths([
            @lists.thm("REVERSE_REVERSE"),
            thm("sd_preserves"),
            @lists.thm("LENGTH_REVERSE"),
          ]),
        ),
      ),
      @logic.split_conjs(),
      arw([]),
      @tactics.mp_tac(at("align_byte_bounds", ["(a1 : Num)"])),
      rw([thm("align_byte")]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "sd_can_split_raw",
    "∀ c : \{bs}, ∀ h : \{bs}, ∀ p : Num, ∀ v : DecodeResult, " +
    "8*LENGTH(c) <= p+7 && (∀ out : \{bs}, ∀ k : Num, v == Ok(out,k) → p < k && sd_preserves(h,REVERSE(out))) → dec_can_split(finish_flate(v),c,REVERSE(h))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.match_mp_tac(at("sd_split_success", [c, h, v])),
      gen,
      @tactics.disch_then(u => {
        @tactics.first_assum(t => @tactics.mp_tac(@drule.match_mp(t)(u)))
      }),
      strip,
      arw([]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "sd_walk_split",
    "∀ seed : \{bs}, ∀ win : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ p : Num, ∀ phase : Phase, " +
    "8*LENGTH(c) <= p+7 → (∀ z : \{bs}, ∀ cap : Num, dec_can_split(sd_walk(seed,win,c,out,out,p,phase,z,cap),c,out))",
    seq([
      gen,
      @tactics.disch_tac,
      gen,
      rw([thm("sd_walk")]),
      @tactics.mp_tac(
        at("sd_can_split_raw", [
          c,
          "REVERSE((out : \{bs}))",
          "(p : Num)",
          "seed_walk(1+(8*LENGTH(APPEND(\{c},(z : \{bs})))-(p : Num)),\{seed},SOME(LENGTH((out : \{bs}))+(cap : Num)),(win : Num),APPEND(c,z),ZState(p,REVERSE(out),(phase : Phase)))",
        ]),
      ),
      rw([@lists.thm("REVERSE_REVERSE")]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            arw([]),
            gen,
            @tactics.disch_then(u => {
              @tactics.mp_tac(@drule.match_mp(thm("sd_seed_success"))(u))
            }),
            rw([thm("history"), thm("cursor")]),
          ]),
          rw([]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

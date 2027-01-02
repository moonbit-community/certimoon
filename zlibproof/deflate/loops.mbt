// Ranked-loop, block, and dirty-word packing wrappers used by the `#hol.wat`
// source-WAT kernel proofs.

///|
let state_lambda : String = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "

///|
let state_all : String = "∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, "

///|
priv struct Fragment {
  safe : @kernel.Thm
  term : @kernel.Thm
}

///|
fn loop_rules() -> Unit raise {
  let family_ty = "(Num,List[Value],List[Value],List[Value],Num,\{heap}) -> Bool"
  let env = [
    "(G : \{@logic.specs_ty})",
    "(fs : List[Cl])",
    "(tabs : List[(Tab_t,List[V_ref])])",
    "(inst : Inst)",
    "(rp : \{sassn})",
  ]
  let inv = "(lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => ∃ t : Num, (ranked : \{family_ty})(t,NIL,lc,gs,ms,h)"
  let loop_rule = @equal.beta_rule(
    at(
      "sl_loop_g",
      env +
      [
        "(NONE : Option[Valtype])",
        "(bs : List[B_e])",
        inv,
        "(q : \{sassn})",
        "(ls : List[\{sassn}])",
        "(NIL : List[Value])",
      ],
    ),
  )
  let (_, res) = @basics.dest_imp(@kernel.concl(loop_rule))
  let (p, _, post, ls) = @logic.triple_l_terms(res)
  let points = (s : String, n : String) => {
    "(\{state_all}\{s}(vs,lc,gs,ms,h) → vs == NIL && (∃ t : Num, t < \{n} && ranked(t,NIL,lc,gs,ms,h)))"
  }
  let env_vars = "∀ G : \{@logic.specs_ty}, \{module_vars}∀ rp : \{sassn}, ∀ ranked : \{family_ty}, ∀ smaller : \{family_ty}, ∀ bs : List[B_e], ∀ q : \{sassn}, ∀ ls : List[\{sassn}], ∀ limit : Num, ∀ p : \{sassn}, "
  let tac = seq([strip(), subst_vars(), arw([]), @meson.asm_meson_tac(ths([]))])
  let conseq = (a : @kernel.Term, b : @kernel.Term, c : @kernel.Term) => {
    seq([
      @tactics.match_mp_tac(thm("sl_conseq_g")),
      @tactics.exists_tac(a),
      @tactics.exists_tac(b),
      @tactics.exists_tac(c),
      @tactics.repeat_tac(@tactics.conj_tac),
    ])
  }
  let lift = seq([
    @tactics.match_mp_tac(thm("sl_pre_g")),
    @tactics.exists_tac(
      tm("\{state_lambda}∃ r : Num, (ranked : \{family_ty})(r,vs,lc,gs,ms,h)"),
    ),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        tac,
        seq([
          @logic.intro_tac(),
          conseq(
            tm("(ranked : \{family_ty})((r : Num))"),
            tm("(q : \{sassn})"),
            tm(
              "CONS((smaller : \{family_ty})((r : Num)),(ls : List[\{sassn}]))",
            ),
          ),
          @tactics.first(
            @list.List([
              solve(rw([@lists.thm("LENGTH")])),
              solve(@tactics.first_assum(t => @tactics.match_accept_tac(t))),
              seq([
                @tactics.gen_tac,
                @tactics.struct_cases_tac(
                  @bool.spec(tm("(i : Num)"), @nums.thm("num_CASES")),
                ),
                rw([@lists.thm("EL"), @lists.thm("HD"), @lists.thm("TL")]),
                tac,
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  ])
  let _ = lemma(
    "enc_loop_safe",
    env_vars +
    "(∀ r : Num, sl_triple_g(G,fs,tabs,inst,rp,ranked(r),bs,q,CONS(smaller(r),ls))) && (∀ r : Num, \{points("smaller(r)","r")}) && \{points("p","(limit+1)")} → sl_triple_g(G,fs,tabs,inst,rp,p,[Loop(Tbv(NONE),bs)],q,ls)",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      conseq(p, post, ls),
      @tactics.first(
        @list.List([
          solve(seq([@tactics.match_mp_tac(loop_rule), lift])),
          seq([rw([@lists.thm("APPEND")]), tac]),
        ]),
      ),
    ]),
  )
  let bvars = "∀ G : \{@logic.specs_ty}, \{module_vars}∀ rp : \{sassn}, ∀ p : \{sassn}, ∀ bs : List[B_e], ∀ q : \{sassn}, ∀ ls : List[\{sassn}], "
  let nil_only = (s : String) => "(\{state_all}\{s}(vs,lc,gs,ms,h) → vs == NIL)"
  let p_var = "(p : \{sassn})"
  let q_var = "(q : \{sassn})"
  let bs_var = "(bs : List[B_e])"
  let ls_var = "(ls : List[\{sassn}])"
  let ot = "(NONE : Option[Valtype])"
  let nil_v = "(NIL : List[Value])"
  let block_code = "[Block(Tbv(NONE),bs)]"
  let rule = at(
    "sl_block_g",
    env + [ot, bs_var, p_var, q_var, q_var, ls_var, nil_v],
  )
  let (b_pre, _, b_post, _) = @logic.triple_l_terms(
    @basics.dest_imp(@kernel.concl(rule)).1,
  )
  let _ = lemma(
    "enc_block_safe",
    bvars +
    "\{nil_only("p")} && \{nil_only("q")} && sl_triple_g(G,fs,tabs,inst,rp,p,bs,q,CONS(q,ls)) → sl_triple_g(G,fs,tabs,inst,rp,p,\{block_code},q,ls)",
    seq([
      strip(),
      @tactics.match_mp_tac(thm("sl_conseq_g")),
      @tactics.exists_tac(b_pre),
      @tactics.exists_tac(b_post),
      exs([ls_var]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(
            seq([
              @tactics.match_mp_tac(rule),
              arw([
                thm("tbv_results"),
                @lists.thm("LENGTH_EQ_NIL"),
                @lists.thm("LENGTH"),
              ]),
            ]),
          ),
          seq([rw([@lists.thm("APPEND")]), @meson.asm_meson_tac(ths([]))]),
        ]),
      ),
    ]),
  )
  let exact = "st(NIL,(lc0 : List[Value]),\{p_var}(NIL,lc0))"
  let bterm = at(
    "sl_term_block",
    env +
    [
      nil_v,
      "(lc0 : List[Value])",
      "\{p_var}(NIL,(lc0 : List[Value]))",
      bs_var,
      ot,
      q_var,
      "CONS(\{q_var},\{ls_var})",
      "(b : Num)",
    ],
  )
  let hyps = "(∀ n : Num, specs_ok(n,G,fs,tabs,inst)) && sl_total_g(G,fs,tabs,inst,rp,p,bs,q,CONS(q,ls),b)"
  let entail = seq([
    exs([p_var]),
    arw([thm("st")]),
    strip(),
    subst_vars(),
    arw([]),
  ])
  let exact_bound = lemma(
    "enc_block_exact",
    bvars +
    "∀ b : Num, ∀ lc0 : List[Value], \{hyps} → sl_term(fs,tabs,inst,\{exact},\{block_code},2+b)",
    seq([
      rw([thm("sl_total_g")]),
      strip(),
      @tactics.match_mp_tac(bterm),
      arw([thm("sl_total_g")]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([@tactics.match_mp_tac(thm("sl_pre_g")), entail]),
          seq([@tactics.match_mp_tac(thm("sl_term_pre")), entail]),
        ]),
      ),
    ]),
  )
  let exact_bound = @bool.ispecl(
    @list.List(
      (
        env +
        [p_var, bs_var, q_var, ls_var, "(b : Num)", "f_locs((f : Wframe))"]
      ).map(tm),
    ),
    exact_bound,
  )
  let rw_term = [
    thm("sl_term"),
    thm("keep"),
    thm("lift"),
    thm("star"),
    thm("st"),
  ]
  let _ = lemma(
    "enc_block_term",
    bvars +
    "∀ b : Num, \{nil_only("p")} && \{hyps} → sl_term(fs,tabs,inst,p,\{block_code},2+b)",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      rw(rw_term),
      strip(),
      have("(vs : List[Value]) == NIL", @meson.asm_meson_tac(ths([]))),
      @logic.subst_only("vs"),
      @tactics.mp_tac(exact_bound),
      arw(rw_term),
      @tactics.disch_then(t => @tactics.match_mp_tac(t)),
      exs(["(fr : \{hprop})"]),
      arw([]),
      exs(["(j : Num)"]),
      arw([]),
      exs(["(h1 : \{heap})", "(h2 : \{heap})"]),
      arw([]),
    ]),
  )
  let ws = "List[Word[32]]"
  let _ = lemma(
    "enc_pack_four",
    "∀ xs : \{bs}, LENGTH(xs) == 4 → serialise_i32(deserialise_i32(xs)) == xs",
    seq([
      strip(),
      @tactics.mp_tac(at("num_of_bytes_bound", ["(xs : \{bs})"])),
      @tactics.mp_tac(at("le_bytes_num_of_bytes", ["(xs : \{bs})"])),
      arw([
        @wasm.thm("serialise_i32"),
        @wasm.thm("deserialise_i32"),
        @words.thm("VAL_WORD"),
        @words.thm("DIMINDEX_32"),
      ]),
      calc(),
      strip(),
      asimp([@arith.thm("MOD_LT")]),
    ]),
  )
  let _ = lemma(
    "enc_pack_dirty",
    "∀ n : Num, ∀ xs : \{bs}, LENGTH(xs) == 4*n → (∃ ys : \{ws}, LENGTH(ys) == n && words_bytes(ys) == xs)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          rw([@arith.thm("MULT_CLAUSES"), @lists.thm("LENGTH_EQ_NIL")]),
          strip(),
          exs(["(NIL : \{ws})"]),
          arw([thm("words_bytes"), @lists.thm("LENGTH")]),
        ]),
        seq([
          strip(),
          have(
            "LENGTH(drop(4,(xs : \{bs}))) == 4*(n : Num)",
            seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
          ),
          have(
            "LENGTH(take(4,(xs : \{bs}))) == 4",
            seq([
              @tactics.match_mp_tac(thm("length_take")),
              @int.asm_arith_tac,
            ]),
          ),
          @tactics.first_assum(t => {
            let ih = @bool.spec(tm("drop(4,(xs : \{bs}))"), t)
            @tactics.first_assum(l => @tactics.strip_assume_tac(@bool.mp(ih, l)))
          }),
          exs(["CONS(deserialise_i32(take(4,(xs : \{bs}))),(ys : \{ws}))"]),
          asimp([
            @lists.thm("LENGTH"),
            thm("words_bytes"),
            thm("enc_pack_four"),
            thm("bulk_join"),
          ]),
        ]),
      ]),
    ),
  )
}

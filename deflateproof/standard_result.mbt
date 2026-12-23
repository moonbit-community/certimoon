// The parent walk and the retry loop return i32 directly. Specialize
// the ranked-loop proofs from crc32proof/loops and logic/termination_control
// to that result type. The loop label still takes no branch arguments.

///|
let family_ty : String = "(Num,List[Value],List[Value],List[Value],Num,\{heap}) -> Bool"

///|
fn result_loop_safety() -> Unit raise {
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
        "SOME(T_num(T_i32))",
        "(bs : List[B_e])",
        inv,
        "(q : \{sassn})",
        "(ls : List[\{sassn}])",
        "(NIL : List[Value])",
      ],
    ),
  )
  let (prem, res) = @basics.dest_imp(@kernel.concl(loop_rule))
  let (head, _, _, labels) = @logic.triple_l_terms(prem)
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
    "enc_result_loop_safe",
    env_vars +
    "(∀ r : Num, sl_triple_g(G,fs,tabs,inst,rp,ranked(r),bs,q,CONS(smaller(r),ls))) && (∀ r : Num, \{points("smaller(r)","r")}) && \{points("p","(limit+1)")} → sl_triple_g(G,fs,tabs,inst,rp,p,[Loop(Tbv(SOME(T_num(T_i32))),bs)],q,ls)",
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
  ignore(head)
  ignore(labels)
}

///|
fn term_intro() -> @tactics.Tactic {
  seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
  ])
}

///|
fn term_take(rule : @kernel.Thm) -> @tactics.Tactic {
  @tactics.first_assum(th => {
    @tactics.strip_assume_tac(@drule.match_mp(rule)(th))
  })
}

///|
fn term_use() -> @tactics.Tactic {
  @tactics.first_assum(th => @tactics.match_mp_tac(th))
}

///|
let term_loop = "APPEND(MAP(v_to_e,vs0),[Basic(Loop(Tbv(SOME(T_num(T_i32))),bs))])"

///|
let term_edge = "∀ s2 : Wstore, ∀ f2 : Wframe, ∀ hole : Lholed, reduce_trans((s,f,MAP(Basic,bs)),(s2,f2,lfill(hole,APPEND(MAP(v_to_e,NIL),[Basic(Br(lh_depth(hole)))]))))"

///|
/// Each iteration spends one reduction entering the loop, at most b in
/// the body, and at most one leaving or restarting the label. The caller's
/// stack below the loop never becomes part of the body.
fn result_loop_bound() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let nil = "(NIL : List[Value])"
  let lists = [
    @lists.thm("LENGTH"),
    @lists.thm("MAP"),
    @lists.thm("APPEND"),
    @lists.thm("APPEND_NIL"),
  ]
  let loop_cases = @bool.gen_all(
    @simp.rewrite_rule(ths(lists + [thm("tb_tf_tbv"), thm("tbv_results")]))(
      specialize(thm("loop_p_cases"), [
        "(s : Wstore)", "(f : Wframe)", "(vs0 : List[Value])", nil, "Tbv(SOME(T_num(T_i32)))",
        "(bs : List[B_e])", "(NIL : List[Valtype])", "[T_num(T_i32)]",
      ]),
    ),
  )
  let body = "bounded(b,(s,f,MAP(Basic,bs))) && no_trap_run((s,f,MAP(Basic,bs)))"
  let _ = lemma(
    "enc_result_bounded_loop_step",
    "∀ b : Num, ∀ k : Num, ∀ bs : List[B_e], ∀ vs0 : List[Value], ∀ s : Wstore, ∀ f : Wframe, \{body} && (\{term_edge} → bounded(k,(s2,f2,\{term_loop}))) → bounded((b+2)+k,(s,f,\{term_loop}))",
    seq([
      term_intro(),
      rw([arith("∀ b : Num, ∀ k : Num, (b+2)+k == SUC(SUC(b+k))")]),
      @tactics.conv_tac(@simp.pure_once_rewrite_conv(ths([thm("bounded_suc")]))),
      term_intro(),
      term_take(loop_cases),
      subst_vars(),
      @tactics.match_mp_tac(thm("bounded_label")),
      arw([]),
      strip,
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(
          ths([@lists.thm("LENGTH_EQ_NIL"), @wasm.thm("lfilled_eq")]),
        ),
      ),
      @logic.split_conjs(),
      subst_vars(),
      rw(lists),
      term_use(),
      @tactics.exists_tac(tm("(lh : Lholed)")),
      arw([]),
    ]),
  )
  let variant = "(Num,Wstore,Wframe) -> Bool"
  let dec = "∀ r : Num, ∀ s : Wstore, ∀ f : Wframe, r < n && ranked(r,s,f) → \{body} && (\{term_edge} → (∃ t : Num, t < r && ranked(t,s2,f2)))"
  let _ = lemma(
    "enc_result_bounded_loop_rank",
    "∀ n : Num, ∀ ranked : \{variant}, ∀ b : Num, ∀ bs : List[B_e], ∀ vs0 : List[Value], ∀ r : Num, ∀ s : Wstore, ∀ f : Wframe, (\{dec}) && r < n && ranked(r,s,f) → bounded(n*(b+2),(s,f,\{term_loop}))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([@bool.conjunct1(@arith.thm("LT"))]),
        seq([
          term_intro(),
          @tactics.first_assum(th => {
            @tactics.mp_tac(
              specialize(th, ["(r : Num)", "(s : Wstore)", "(f : Wframe)"]),
            )
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              arw([]),
              @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
            ]),
          ),
          rw([arith("∀ n : Num, ∀ b : Num, SUC(n)*b == b+n*b")]),
          @tactics.match_mp_tac(thm("enc_result_bounded_loop_step")),
          arw([]),
          strip,
          @tactics.first_assum(th => {
            @tactics.first_assum(h => {
              @tactics.strip_assume_tac(@drule.match_mp(th)(h))
            })
          }),
          @tactics.first_assum(th => {
            @tactics.match_mp_tac(@bool.spec(tm("(ranked : \{variant})"), th))
          }),
          @tactics.exists_tac(tm("(t : Num)")),
          arw([]),
          @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac),@list.List([
            seq([term_intro(), term_use(), arw([]), @int.asm_arith_tac]),
            @int.asm_arith_tac,
          ])),
        ]),
      ]),
    ),
  )
}

///|
/// The family ranked(r) freezes the rank. The head label smaller(r) may
/// present the strictly smaller rank in whatever form is most convenient
/// for sym_prove, including a disjunction or a hidden local.
fn result_loop_rule() -> Unit raise {
  let family = "(Num) -> \{sassn}"
  let all = "∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, "
  let point = (p : String, n : String) => {
    "(\{all}\{p}(vs,lc,gs,ms,h) → (∃ t : Num, t < \{n} && ranked(t,NIL,lc,gs,ms,h)))"
  }
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let env = "∀ G : \{@logic.specs_ty}, \{module_vars}∀ rp : \{sassn}, "
  let term_specs = "(∀ n : Num, specs_ok(n,G,fs,tabs,inst))"
  let total = "sl_total_g(G,fs,tabs,inst,rp,ranked(r),bs,q,CONS(smaller(r),ls),b)"
  let hyps = "(\{term_specs} && (∀ r : Num, r <= limit → \{total}) && (∀ r : Num, \{point("smaller(r)","r")}))"
  let vars = "\{env}∀ ranked : \{family}, ∀ smaller : \{family}, ∀ bs : List[B_e], ∀ q : \{sassn}, ∀ ls : List[\{sassn}], ∀ limit : Num, ∀ b : Num, "
  let s_inv = "(t : Num) => (u : Wstore) => (w : Wframe) => keep((fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),(inst : Inst),lift((ranked : \{family})(t),(fr : \{@logic.hprop})),u,w,NIL)"
  let run = specialize(thm("enc_result_bounded_loop_rank"), [
    "(limit : Num)+1", s_inv, "(b : Num)", "(bs : List[B_e])", "(vs : List[Value])",
  ])
  let lists = [@lists.thm("MAP"), @lists.thm("APPEND")]
  let _ = lemma(
    "enc_result_sl_loop_term",
    "\{vars}∀ p : \{sassn}, \{hyps} && \{point("p","(limit+1)")} → sl_term(fs,tabs,inst,p,[Loop(Tbv(SOME(T_num(T_i32))),bs)],(limit+1)*(b+2))",
    seq([
      term_intro(),
      rw([thm("sl_term")] + lists),
      term_intro(),
      forward2_3(thm("keep_rank")),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.mp_tac(run),
      @logic.beta_goal(),
      @tactics.disch_then(th => @tactics.match_mp_tac(th)),
      @tactics.exists_tac(tm("(t : Num)")),
      arw([]),
      term_intro(),
      have("(r : Num) <= (limit : Num)", @int.asm_arith_tac),
      @tactics.first_assum(th => {
        @tactics.first_assum(h => @tactics.assume_tac(@drule.match_mp(th)(h)))
      }),
      forward2_3(thm("sl_total_entry")),
      rw(lists),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      arw([]),
      @tactics.first_assum(th => {
        if @logic.head_name(@kernel.concl(th)) == "sl_total_g" {
          @tactics.assume_tac(
            @bool.conjunct1(@simp.rewrite_rule(ths([thm("sl_total_g")]))(th)),
          )
        } else {
          @tactics.no_tac
        }
      }),
      forward2_3(thm("sl_open_safe")),
      rw(lists),
      @tactics.disch_tac,
      strip,
      @logic.forward2(@simp.rewrite_rule(ths(lists))(thm("safer_back_edge"))),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("keep_rank")),
      @tactics.exists_tac(tm("(smaller : \{family})((r : Num))")),
      @tactics.exists_tac(tm("(vs' : List[Value])")),
      arw([]),
      term_use(),
    ]),
    doc="Freeze the rank at entry to each iteration. The head label must recover the invariant at a strictly smaller rank. Each iteration pays for the body, entering the loop, and leaving or restarting its label.",
  )
}

///|
fn forward2_3(rule : @kernel.Thm) -> @tactics.Tactic raise {
  if @basics.conjuncts(@basics.dest_imp(@basics.strip_forall(@kernel.concl(rule)).1).0).length() == 2 {
    return @logic.forward2(rule)
  }
  @tactics.first_assum(a=>@tactics.first_assum(b=>@tactics.first_assum(c=>
    @tactics.mp_tac(@drule.match_mp(rule)(@bool.conj(a,@bool.conj(b,c)))))))
}

///|
fn result_loop_term(
  specs : @kernel.Thm,
  body : @kernel.Thm,
  rank : @kernel.Term,
  limit : @kernel.Term,
  pre : @kernel.Term,
  decrease : @tactics.Tactic,
  entry : @tactics.Tactic,
) -> @kernel.Thm raise {
  guard @logic.args_of(@kernel.concl(body), "sl_total_g", 10) is Some(a) else {
    raise Failure("loop_term: expected a total body triple")
  }
  guard @logic.args_of(a[8], "CONS", 2) is Some([first, rest]) else {
    raise Failure("loop_term: expected a loop label")
  }
  let args = a[:5].to_owned() +
    [
      @kernel.mk_abs(rank, a[5]),
      @kernel.mk_abs(rank, first),
      a[6],
      a[7],
      rest,
      limit,
      a[9],
      pre,
    ]
  let rule = @bool.ispecl(@list.List(args), thm("enc_result_sl_loop_term"))
  let (prem, init) = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0)
  let (all, dec) = @basics.dest_conj(@basics.dest_conj(prem).1)
  let (r, obligation) = @basics.dest_forall(all)
  let le = @kernel.vsubst(
    @list.List([(rank, r)]),
    @basics.dest_imp(obligation).0,
  )
  let beta = @equal.try_conv(@equal.redepth_conv(@equal.beta_conv))
  let frozen = @bool.gen(rank, @bool.disch(le, body))
  let body_proof = @kernel.eq_mp(
    @equal.sym(beta(all)),
    @equal.conv_rule(beta, frozen),
  )
  let dec_th = @tactics.prove(dec, seq([@logic.beta_goal(), decrease]))
  let init_th = @tactics.prove(init, seq([@logic.beta_goal(), entry]))
  @equal.conv_rule(@equal.rand_conv(@calc_num.num_reduce_conv),
    @bool.mp(
      rule,
      @bool.conj(@bool.conj(specs, @bool.conj(body_proof, dec_th)), init_th),
    ),
  )
}

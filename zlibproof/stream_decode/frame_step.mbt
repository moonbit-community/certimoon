// Step 3: Extend sd_spec with raw_body (function 17) and prove the active
// paths of step_body (function 16), lifting through inflate_step (export 14).

///|
fn sd_step_spec_rules() -> Unit raise {
  let raw_args = sd_raw_contract_terms().join(",")
  let raw_ex = sd_raw_contract_vars().map(v => "∃ \{v}, ").join("")
  let props = "(inst : Inst),(a : Num),(P : \{@logic.fprop}),(Q : \{@logic.fprop})"
  def(
    "sd_raw_spec",
    "sd_raw_spec(\{props}) == (a == sfunc_ind(inst,19) && (\{raw_ex}P == sd_raw_pre(\{raw_args}) && Q == sd_raw_post(\{raw_args})))",
  )
  def(
    "sd_step_spec",
    "sd_step_spec(\{props}) == (sd_spec(inst,a,P,Q) || sd_raw_spec(inst,a,P,Q))",
  )
  let native = decoder_manifest.functions[19]
  let types = (ts : Array[String]) => {
    if ts.is_empty() {
      "(NIL : List[Valtype])"
    } else {
      "[" +
      ts
      .map(t => if t == "i32" { "T_num(T_i32)" } else { "T_vec(T_v128)" })
      .join(",") +
      "]"
    }
  }
  let raw_proto = sd_raw_proto()
  let witnesses = [
    types(native.params),
    types(native.results),
    types(native.locals),
    "sd_raw_body_code",
    "(\{raw_proto.zeros()} : List[Value])",
  ]
  let _ = lemma(
    "sd_retarget_g",
    "∀ G : \{@logic.specs_ty}, " +
    mod_vars +
    "∀ rp : \{@logic.sassn}, ∀ p : \{@logic.sassn}, ∀ bs : List[B_e], ∀ q : \{@logic.sassn}, ∀ ls : List[\{@logic.sassn}], " +
    "(∀ n : Num, specs_ok(n,sd_spec(inst),fs,tabs,inst)) && sl_triple_g(sd_spec(inst),fs,tabs,inst,rp,p,bs,q,ls) → " +
    "sl_triple_g(G,fs,tabs,inst,rp,p,bs,q,ls)",
    seq([
      rw([thm("sl_triple_g")]),
      strip,
      @tactics.first_x_assum(u => @tactics.match_mp_tac(u)),
      arw([]),
    ]),
  )
  let raw_arity_tac = seq([
    rw([thm("sd_raw_pre"), thm("sd_raw_post")]),
    arity_tac(),
  ])
  let raw_ok = lemma(
    "sd_raw_specs_ok",
    mod_vars +
    "sd_natives(inst,fs) → (∀ n : Num, specs_ok(n,sd_raw_spec(inst),fs,tabs,inst))",
    seq([
      gen,
      @tactics.disch_then(nat_th => {
        let specs0 = @bool.mp(
          @bool.ispecl(@list.List(mod_args.map(tm)), thm("sd_module_specs")),
          nat_th,
        )
        let raw_tot_fn = (args_t : Array[@kernel.Term]) => {
          let tot = @bool.mp(
            @bool.ispecl(
              @list.List(mod_args.map(tm) + args_t),
              thm("sd_raw_body_total"),
            ),
            nat_th,
          )
          @bool.conjunct1(
            @simp.pure_once_rewrite_rule(ths([thm("sl_total_g")]))(tot),
          )
        }
        seq(
          [
            @tactics.strip_assume_tac(
              @simp.pure_rewrite_rule(ths([thm("sd_natives")]))(nat_th),
            ),
            @tactics.match_mp_tac(thm("sl_funs_g")),
            gen,
            @simp.pure_rewrite_tac(ths([thm("sd_raw_spec")])),
            strip,
            @logic.subst_vars(),
          ] +
          witnesses.map(s => @tactics.exists_tac(tm(s))) +
          [
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(
                  seq([
                    @tactics.x_gen_tac(tm("(args : List[Value])")),
                    @tactics.conv_tac(sd_beta()),
                    @tactics.match_mp_tac(thm("sd_retarget_g")),
                    @tactics.thenl(
                      @tactics.conj_tac,
                      @list.List([
                        @tactics.accept_tac(specs0),
                        @tactics.accept_tac(
                          normal(
                            raw_tot_fn(
                              (sd_raw_contract_terms() + ["(args : List[Value])"]).map(
                                tm,
                              ),
                            ),
                          ),
                        ),
                      ]),
                    ),
                  ]),
                ),
                @logic.solve(zeros_tac()),
                @logic.solve(raw_arity_tac),
              ]),
            ),
          ],
        )
      }),
    ]),
    kind="lemma",
  )
  let step_ok_th = lemma(
    "sd_step_specs_ok",
    mod_vars +
    "sd_natives(inst,fs) → (∀ n : Num, specs_ok(n,sd_step_spec(inst),fs,tabs,inst))",
    seq([
      gen,
      @tactics.disch_then(nat_th => {
        let s0 = @bool.mp(
          @bool.ispecl(@list.List(mod_args.map(tm)), thm("sd_module_specs")),
          nat_th,
        )
        let s1 = @bool.mp(
          @bool.ispecl(@list.List(mod_args.map(tm)), raw_ok),
          nat_th,
        )
        seq([
          gen,
          rw([thm("specs_ok"), thm("sd_step_spec")]),
          @tactics.thenl(
            strip,
            @list.List([
              seq([
                @tactics.match_mp_tac(
                  @simp.pure_rewrite_rule(ths([thm("specs_ok")]))(
                    @bool.spec(tm("(n : Num)"), s0),
                  ),
                ),
                arw([]),
              ]),
              seq([
                @tactics.match_mp_tac(
                  @simp.pure_rewrite_rule(ths([thm("specs_ok")]))(
                    @bool.spec(tm("(n : Num)"), s1),
                  ),
                ),
                arw([]),
              ]),
            ]),
          ),
        ])
      }),
    ]),
    kind="lemma",
  )
  let _ = lemma(
    "sd_lift_step",
    mod_vars +
    "∀ rp : \{@logic.sassn}, ∀ p : \{@logic.sassn}, ∀ bs : List[B_e], ∀ q : \{@logic.sassn}, ∀ ls : List[\{@logic.sassn}], " +
    "sl_triple_g(sd_spec(inst),fs,tabs,inst,rp,p,bs,q,ls) → sl_triple_g(sd_step_spec(inst),fs,tabs,inst,rp,p,bs,q,ls)",
    seq([
      rw([thm("sl_triple_g"), thm("specs_ok"), thm("sd_step_spec")]),
      strip,
      @tactics.first_x_assum(u => @tactics.match_mp_tac(u)),
      arw([]),
      strip,
      @tactics.first_x_assum(u => @tactics.match_mp_tac(u)),
      arw([]),
    ]),
  )
  let raw_member = lemma(
    "sd_raw_body_member",
    "∀ inst : Inst, " +
    sd_raw_contract_vars().map(v => "∀ \{v}, ").join("") +
    "sd_step_spec(inst,sfunc_ind(inst,19),sd_raw_pre(\{raw_args}),sd_raw_post(\{raw_args}))",
    seq(
      [
        gen,
        @simp.pure_rewrite_tac(ths([thm("sd_step_spec"), thm("sd_raw_spec")])),
        @tactics.disj2_tac,
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([@tactics.refl_tac, @tactics.all_tac]),
        ),
      ] +
      sd_raw_contract_terms().map(v => @tactics.exists_tac(tm(v))) +
      [@tactics.conj_tac, @tactics.refl_tac],
    ),
  )
  let table = @kernel.assume_rule(tm(native_fact))
  let ok = @bool.mp(@bool.spec_all(step_ok_th), table)
  let rows = @bool.conjuncts_rule(
    @simp.pure_rewrite_rule(ths([thm("sd_natives")]))(table),
  ).to_array()
  let raw_tot = @bool.mp(@bool.spec_all(thm("sd_raw_body_total")), table)
  let (raw_s, raw_t) = @bool.conj_pair(
    @simp.pure_once_rewrite_rule(ths([thm("sl_total_g")]))(raw_tot),
  )
  let sa = parts(@kernel.concl(raw_s))
  let lifted_s = @bool.mp(
    @bool.ispecl(@list.List(sa[1:9].to_owned()), thm("sd_lift_step")),
    raw_s,
  )
  let total = @bool.gen(
    tm("(args : List[Value])"),
    @logic.total_g(lifted_s, raw_t),
  )
  let vs = tm("(vs0 : List[Value])")
  let lc = tm("(lc0 : List[Value])")
  let call = @logic.call_term(
    ok,
    @bool.spec_all(raw_member),
    rows[19],
    total,
    vs,
    lc,
    tm("(\{raw_proto.zeros()} : List[Value])"),
    zeros_tac(),
    raw_arity_tac,
  )
  let closed = @bool.genl(
    @list.List((mod_args + sd_raw_contract_terms()).map(tm) + [vs, lc]),
    @bool.disch(@kernel.concl(table), call),
  )
  assert_true(@kernel.hyp(closed).is_empty(), msg="sd_raw_body_call_term")
  @logic.record("sd_raw_body_call_term", closed, kind="lemma")
}

///|
fn sd_step_ok_hyp() -> @kernel.Thm raise {
  @kernel.assume_rule(
    tm(
      "∀ n : Num, specs_ok(n,sd_step_spec(\{inst}),(fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),\{inst})",
    ),
  )
}

///|
fn sd_step_then(a : Piece, b : Piece) -> Piece raise {
  let rule = @drule.match_mp(thm("sl_seq_g"))(@bool.conj(a.safe, b.safe))
  let app = @simp.pure_rewrite_conv(ths([@lists.thm("APPEND")]))
  let safe = @equal.conv_rule(
    @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(app))),
    rule,
  )
  let term = @logic.term_seq(sd_step_ok_hyp(), a.safe, a.term, b.term)
  Piece::{ safe, term, }
}

///|
fn sd_lift_piece(pc : Piece) -> Piece raise {
  let sa = parts(@kernel.concl(pc.safe))
  let safe = @bool.mp(
    @bool.ispecl(@list.List(sa[1:9].to_owned()), thm("sd_lift_step")),
    pc.safe,
  )
  // Also replace module_ok() hypothesis in term with sd_step_ok_hyp() via sd_step_ok_to_spec!
  let ok_from_step = @bool.mp(
    @bool.ispecl(@list.List(mod_args.map(tm)), thm("sd_step_to_spec_ok")),
    sd_step_ok_hyp(),
  )
  let term = @bool.prove_hyp(ok_from_step, pc.term)
  Piece::{ safe, term, }
}

///|
fn sd_step_scalar(
  name : String,
  body : @kernel.Term,
  from : @kernel.Term,
  ops : Array[@kernel.Term],
  until : @kernel.Term,
  vcs~ : Array[@tactics.Tactic] = [],
  rws~ : Array[@kernel.Thm] = [],
) -> Piece raise {
  let safe = scalar_safe(name, body, from, ops, until, vcs~, rws~)
  Piece::{ safe, term: @logic.term_of_bound(sd_step_ok_hyp(), safe), }
}

///|
fn sd_step_branch(
  op : @kernel.Term,
  c : String,
  yes : Piece,
  no : Piece,
  post : @kernel.Term,
) -> Piece raise {
  let test_ = word(c)
  let pos = tm("!(\{test_} == word(0))")
  let neg = tm("\{test_} == word(0)")
  let op_args = parts(op)
  let ty = @kernel.rand(op_args[0])
  let step_block = (piece : Piece) => {
    let a = parts(@kernel.concl(piece.safe))
    let stack = parts(a[5])
    let post_b = a[7]
    let open_stack = @kernel.is_var(a[8])
    let outer = if open_stack { a[8] } else { parts(a[8])[1] }
    let rule = @bool.ispecl(
      @list.List(a[:5].to_owned() + stack + [ty, a[6], post_b, outer]),
      thm("sl_block_st_g"),
    )
    let app = @simp.pure_rewrite_rule(
      ths([@lists.thm("APPEND"), @class.thm("ETA_AX")]),
    )
    let normalized = app(normal(rule))
    let label = @kernel.rand(@basics.dest_imp(@kernel.concl(normalized)).0)
    let bind = if open_stack {
      (label, a[8])
    } else {
      (parts(label)[0], parts(a[8])[0])
    }
    let supplied = if @basics.aconv(bind.0, bind.1) {
      app(normal(piece.safe))
    } else {
      app(normal(@kernel.inst_rule(@list.List([bind]), piece.safe)))
    }
    let safe = @bool.mp(normalized, supplied)
    let term = @logic.block_term(
      sd_step_ok_hyp(),
      @logic.total_g(piece.safe, piece.term),
      stack[0],
      ty,
    )
    Piece::{ safe, term, }
  }
  let arm = (piece : Piece, cond : @kernel.Term) => {
    step_block(
      piece.post_under(
        post,
        cond,
        @tactics.first(
          @list.List([
            @logic.solve(rw([])),
            seq([
              arw([thm("st"), thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX"), @lists.thm("APPEND")]),
              @tactics.try_tac(
                seq([
                  @tactics.repeat_tac(@tactics.gen_tac),
                  @tactics.disch_then(@tactics.strip_assume_tac),
                  @tactics.repeat_tac(@tactics.conj_tac),
                  @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
                  @tactics.try_tac(@logic.solve(arw([]))),
                  @tactics.try_tac(
                    @logic.solve(
                      seq([
                        @tactics.first_x_assum(u => {
                          let hd = @basics.strip_comb(@kernel.concl(u)).0
                          if @kernel.is_const(hd) &&
                            @kernel.dest_const(hd).0 == "star" {
                            let offs = [0, 4, 12, 20, 36, 124, 128, 132].map(k => {
                              @words.word_reduce_conv(tm("val((word(\{k}) : Word[32]))"))
                            })
                            @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars() + offs))(u))
                          } else {
                            @tactics.no_tac
                          }
                        }),
                        rw(sd_stars()),
                        @tactics.first_assum(u => @tactics.accept_tac(u)),
                      ]),
                    ),
                  ),
                ]),
              ),
            ]),
          ]),
        ),
        tm("true"),
      ),
    )
  }
  let y = arm(yes, pos)
  let n = arm(no, neg)
  let a = parts(@kernel.concl(y.safe))
  let args = a[:5].to_owned() +
    parts(a[5]) +
    [tm(test_)] +
    op_args +
    [a[7], a[8]]
  let cond = @bool.ispecl(@list.List(args), thm("sl_if_st_g"))
  let safe = @bool.mp(
    cond,
    @bool.conj(@bool.disch(pos, y.safe), @bool.disch(neg, n.safe)),
  )
  let term = @logic.if_term(@bool.disch(pos, y.term), @bool.disch(neg, n.term))
  let reduce = @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))
  Piece::{ safe: reduce(safe), term: reduce(term), }
}

///|
fn sd_call_raw(
  body : @kernel.Term,
  args : Array[String],
  locals : Array[String],
  prefix~ : Array[String] = [],
) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  let spec = @bool.ispecl(
    @list.List(([inst] + args).map(tm)),
    thm("sd_raw_body_member"),
  )
  let pq = parts(@kernel.concl(spec))
  let index = @kernel.rand(pq[1])
  let vs = tm("(\{values(prefix)} : List[Value])")
  let lc = tm(values(locals))
  let apply = @bool.ispecl(
    @list.List(a[:5].to_owned() + [index, pq[2], pq[3], vs, lc, a[8]]),
    thm("sl_call_g"),
  )
  let table = @kernel.assume_rule(tm(native_fact))
  let term = @bool.mp(
    @bool.ispecl(
      @list.List((mod_args + args).map(tm) + [vs, lc]),
      thm("sd_raw_body_call_term"),
    ),
    table,
  )
  Piece::{ safe: normal(@bool.mp(apply, spec)), term: normal(term), }
}

///|
fn sd_step_prove(
  label : String,
  goal : @kernel.Term,
  tac : @tactics.Tactic,
) -> @kernel.Thm raise {
  @tactics.prove(goal, seq([tac, @logic.show_goal(label)])) catch {
    e => raise Failure("sd_step(\{label}): " + e.to_string())
  }
}

///|
fn sd_step_math_rules() -> Unit raise {
  let xs = sd_xs
  let _ = lemma(
    "sd_step_to_spec_ok",
    mod_vars +
    "(∀ n : Num, specs_ok(n,sd_step_spec(inst),fs,tabs,inst)) → (∀ n : Num, specs_ok(n,sd_spec(inst),fs,tabs,inst))",
    seq([
      rw([thm("specs_ok"), thm("sd_step_spec")]),
      strip,
      @tactics.first_x_assum(u => @tactics.match_mp_tac(u)),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_write_same32",
    "∀ xs : \{bs}, ∀ k : Num, k+4 <= LENGTH(xs) → sd_write(xs,k,word(sd_at(xs,k))) == xs",
    seq([
      strip,
      rw([thm("sd_write")]),
      @simp.asm_simp_tac(ths([thm("sd_at_word"), thm("bulk_join")])),
    ]),
  )
  let patch = (b : String, a : String, n : String, y : String) => {
    "APPEND(take(\{a},\{b}),APPEND(\{y},drop(\{n},drop(\{a},\{b}))))"
  }
  let p1 = patch(xs, "(a1 : Num)", "(n1 : Num)", "(y1 : \{bs})")
  let p2 = patch(xs, "(a2 : Num)", "(n2 : Num)", "(y2 : \{bs})")
  let p12 = patch(p1, "(a2 : Num)", "(n2 : Num)", "(y2 : \{bs})")
  let p21 = patch(p2, "(a1 : Num)", "(n1 : Num)", "(y1 : \{bs})")
  let _ = lemma(
    "sd_patch_inside",
    "∀ xs : \{bs}, ∀ i : Num, ∀ n : Num, ∀ ys : \{bs}, ∀ j : Num, " +
    "i+n <= LENGTH(xs) && LENGTH(ys) == n && i <= j && j < i+n → " +
    "EL(j,APPEND(take(i,xs),APPEND(ys,drop(n,drop(i,xs))))) == EL(j-i,ys)",
    seq([
      strip,
      @logic.have(
        "(i : Num) <= LENGTH(\{xs}) && !((j : Num) < i) && j-i < (n : Num)",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([@lists.thm("EL_APPEND"), thm("length_take")])),
    ]),
  )
  let _ = lemma(
    "sd_patch_comm",
    "∀ xs : \{bs}, ∀ a1 : Num, ∀ n1 : Num, ∀ y1 : \{bs}, ∀ a2 : Num, ∀ n2 : Num, ∀ y2 : \{bs}, " +
    "a1+n1 <= LENGTH(xs) && a2+n2 <= LENGTH(xs) && LENGTH(y1) == n1 && LENGTH(y2) == n2 && (a1+n1 <= a2 || a2+n2 <= a1) → " +
    "\{p12} == \{p21}",
    seq([
      strip,
      sd_fact("sd_patch_length", [xs, "(a1 : Num)", "(n1 : Num)", "(y1 : \{bs})"], arw([])),
      sd_fact("sd_patch_length", [xs, "(a2 : Num)", "(n2 : Num)", "(y2 : \{bs})"], arw([])),
      sd_fact("sd_patch_length", [p1, "(a2 : Num)", "(n2 : Num)", "(y2 : \{bs})"], arw([])),
      sd_fact("sd_patch_length", [p2, "(a1 : Num)", "(n1 : Num)", "(y1 : \{bs})"], arw([])),
      @simp.pure_once_rewrite_tac(ths([@lists.thm("LIST_EQ")])),
      arw([]),
      @tactics.x_gen_tac(tm("(j : Num)")),
      @tactics.disch_tac,
      @tactics.thenl(
        @class.asm_cases_tac(tm("(a1 : Num) <= (j : Num) && j < a1+(n1 : Num)")),
        @list.List([
          seq([
            @logic.have(
              "(j : Num) < (a2 : Num) || a2+(n2 : Num) <= j",
              @int.asm_arith_tac,
            ),
            sd_fact("sd_patch_other", [p1, "(a2 : Num)", "(n2 : Num)", "(y2 : \{bs})", "(j : Num)"], seq([arw([]), @int.asm_arith_tac])),
            sd_fact("sd_patch_inside", [xs, "(a1 : Num)", "(n1 : Num)", "(y1 : \{bs})", "(j : Num)"], arw([])),
            sd_fact("sd_patch_inside", [p2, "(a1 : Num)", "(n1 : Num)", "(y1 : \{bs})", "(j : Num)"], arw([])),
            arw([]),
          ]),
          @tactics.thenl(
            @class.asm_cases_tac(tm("(a2 : Num) <= (j : Num) && j < a2+(n2 : Num)")),
            @list.List([
              seq([
                @logic.have(
                  "(j : Num) < (a1 : Num) || a1+(n1 : Num) <= j",
                  @int.asm_arith_tac,
                ),
                sd_fact("sd_patch_other", [p2, "(a1 : Num)", "(n1 : Num)", "(y1 : \{bs})", "(j : Num)"], seq([arw([]), @int.asm_arith_tac])),
                sd_fact("sd_patch_inside", [xs, "(a2 : Num)", "(n2 : Num)", "(y2 : \{bs})", "(j : Num)"], arw([])),
                sd_fact("sd_patch_inside", [p1, "(a2 : Num)", "(n2 : Num)", "(y2 : \{bs})", "(j : Num)"], arw([])),
                arw([]),
              ]),
              seq([
                @logic.have(
                  "((j : Num) < (a1 : Num) || a1+(n1 : Num) <= j) && (j < (a2 : Num) || a2+(n2 : Num) <= j)",
                  @int.asm_arith_tac,
                ),
                @logic.split_conjs(),
                sd_fact("sd_patch_other", [p1, "(a2 : Num)", "(n2 : Num)", "(y2 : \{bs})", "(j : Num)"], seq([arw([]), @int.asm_arith_tac])),
                sd_fact("sd_patch_other", [xs, "(a1 : Num)", "(n1 : Num)", "(y1 : \{bs})", "(j : Num)"], seq([arw([]), @int.asm_arith_tac])),
                sd_fact("sd_patch_other", [p2, "(a1 : Num)", "(n1 : Num)", "(y1 : \{bs})", "(j : Num)"], seq([arw([]), @int.asm_arith_tac])),
                sd_fact("sd_patch_other", [xs, "(a2 : Num)", "(n2 : Num)", "(y2 : \{bs})", "(j : Num)"], seq([arw([]), @int.asm_arith_tac])),
                arw([]),
              ]),
            ]),
          ),
        ]),
      ),
    ]),
  )
  def(
    "sd_raw_rep",
    "sd_raw_rep(\{sd_state},(v : StreamDecState)) == (sd_at(state,24) == 0 && sd_rep(state,v))",
    doc="Raw DEFLATE suspended state representation: format 0 and a valid raw_body continuation.",
  )
  let _ = lemma(
    "sd_rep_running",
    "∀ state : \{bs}, ∀ v : StreamDecState, sd_rep(state,v) → sd_running_rep(state,v)",
    seq([
      rw([thm("sd_rep"), thm("sd_running_rep")]),
      strip,
      arw([]),
      sd_fact("sd_running_valid", [sd_state], arw([])),
      @tactics.undisch_tac(tm("sd_valid(\{sd_state})")),
      arw([]),
      strip,
      arw([]),
      sd_witness(["(seed : \{bs})", "(c : \{bs})", "(out : \{bs})"]),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_raw_rep_live",
    "∀ state : \{bs}, ∀ v : StreamDecState, ∀ seed : \{bs}, sd_raw_rep(state,v) → sd_live(sd_raw_rep,state,seed,v)",
    seq([
      rw([thm("sd_raw_rep"), thm("sd_live")]),
      strip,
      @tactics.disj2_tac,
      @tactics.first_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "sd_rep" {
          @tactics.strip_assume_tac(
            @simp.rewrite_rule(ths([thm("sd_rep"), thm("sd_residual")]))(u),
          )
        } else {
          @tactics.no_tac
        }
      }),
      arw([]),
    ]),
  )
  let eof = word("eof")
  let ys = sd_bulk_ys
  let tail = "(tail : \{bs})"
  let init = "APPEND(sd_initial,\{tail})"
  let xs_eof = "sd_write(\{sd_cleared(xs)},20,\{eof})"
  let seeded = sd_dict_written().replace_all(old=xs, new=xs_eof)
  let raw_p2 = "sd_write(if \{word("has")} == word(0) { \{xs_eof} } else { \{seeded} },12,word(2))"
  let seed_e = "(if \{word("has")} == word(0) { (NIL : \{bs}) } else { \{ys} })"
  let target = "sd_seed_view(sd_seed_scratch(\{tail},\{seed_e}),\{seed_e},\{eof})"
  let _ = lemma(
    "sd_write_comm",
    "∀ xs : \{bs}, ∀ a1 : Num, ∀ x1 : Word[32], ∀ a2 : Num, ∀ x2 : Word[32], " +
    "a1+4 <= LENGTH(xs) && a2+4 <= LENGTH(xs) && (a1+4 <= a2 || a2+4 <= a1) → " +
    "sd_write(sd_write(xs,a1,x1),a2,x2) == sd_write(sd_write(xs,a2,x2),a1,x1)",
    seq([
      strip,
      rw([thm("sd_write")]),
      @tactics.match_mp_tac(thm("sd_patch_comm")),
      arw([thm("serialise_i32_length")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_seed_comm_20",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ eof : Word[32], 40960 <= LENGTH(xs) && LENGTH(ys) < 2147483648 → " +
    "sd_write(sd_write(\{sd_dict_after("sd_write(\{xs},20,\{eof})")},56,\{sd_dict_k}),60,\{sd_dict_pos}) == " +
    "sd_write(sd_write(sd_write(\{sd_dict_after(xs)},56,\{sd_dict_k}),60,\{sd_dict_pos}),20,\{eof})",
    seq([
      strip,
      sd_fact("sd_dict_span", [ys], arw([])),
      sd_fact("sd_write_view", [xs, "20", eof], @int.asm_arith_tac),
      sd_fact("sd_dict_written", [xs, ys], arw([])),
      sd_fact("sd_write_view", [sd_dict_after(xs), "56", sd_dict_k], @int.asm_arith_tac),
      @logic.have(
        "LENGTH(take(val(\{sd_dict_k}),drop(val(\{sd_dict_base}),\{ys}))) == val(\{sd_dict_k})",
        seq([@tactics.match_mp_tac(thm("bulk_slice_length")), @int.asm_arith_tac]),
      ),
      @tactics.thenl(
        @tactics.subgoal_then(
          tm("\{sd_dict_after("sd_write(\{xs},20,\{eof})")} == sd_write(\{sd_dict_after(xs)},20,\{eof})"),
          h => rw([h]),
        ),
        @list.List([
          seq([
            rw([thm("sd_write")]),
            @tactics.match_mp_tac(thm("sd_patch_comm")),
            arw([thm("serialise_i32_length")]),
            @int.asm_arith_tac,
          ]),
          @tactics.all_tac,
        ]),
      ),
      @tactics.thenl(
        @tactics.subgoal_then(
          tm("sd_write(sd_write(\{sd_dict_after(xs)},20,\{eof}),56,\{sd_dict_k}) == sd_write(sd_write(\{sd_dict_after(xs)},56,\{sd_dict_k}),20,\{eof})"),
          h => rw([h]),
        ),
        @list.List([
          seq([@tactics.match_mp_tac(thm("sd_write_comm")), @int.asm_arith_tac]),
          @tactics.all_tac,
        ]),
      ),
      @tactics.match_mp_tac(thm("sd_write_comm")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_fresh_raw_rep",
    "∀ tail : \{bs}, ∀ ys : \{bs}, ∀ has : Word[32], ∀ eof : Word[32], " +
    "40704 <= LENGTH(tail) && LENGTH(ys) < 2147483648 && val(eof) <= 1 → " +
    "\{raw_p2.replace_all(old=xs, new=init)} == \{target} && " +
    "sd_running_rep(\{target},dec_start(\{seed_e})) && LENGTH(\{target}) == LENGTH(\{init}) && " +
    "drop(40960,\{target}) == drop(40960,\{init}) && sd_at(\{target},40) == 0 && sd_at(\{target},24) == 0",
    seq([
      strip,
      @logic.have(
        "LENGTH(\{init}) == 256+LENGTH(\{tail})",
        rw([@lists.thm("LENGTH_APPEND"), thm("sd_initial_length")]),
      ),
      @logic.have(
        "\{sd_cleared(init)} == \{init}",
        rw([thm("sd_start_zero_0"), thm("sd_start_zero_4")]),
      ),
      @logic.have(
        "\{raw_p2.replace_all(old=xs, new=init)} == \{target}",
        seq([
          arw([]),
          @tactics.thenl(
            @class.asm_cases_tac(tm("\{word("has")} == word(0)")),
            @list.List([
              arw([
                thm("sd_absent_dictionary"),
                thm("sd_start_zero_0"),
                thm("sd_start_zero_4"),
              ]),
              seq([
                arw([]),
                sd_fact("sd_seed_comm_20", [init, ys, eof], @int.asm_arith_tac),
                sd_fact("sd_dictionary_image", [tail, ys], arw([])),
                sd_fact("sd_dict_span", [ys], arw([])),
                sd_fact("sd_dict_count", [ys], arw([])),
                arw([thm("sd_seed_view")]),
              ]),
            ]),
          ),
        ]),
      ),
      arw([]),
      sd_fact("sd_started_fresh", [tail, seed_e, eof], arw([])),
      @tactics.undisch_tac(tm("sd_started(\{init},dec_start(\{seed_e}),\{target},\{eof})")),
      rw([thm("sd_started"), thm("sd_frame_same"), thm("sd_initial_cells")]),
      strip,
      arw([thm("sd_running_rep")]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @int.asm_arith_tac,
          seq([
            @tactics.undisch_tac(
              tm("sd_account(\{target},dec_start(\{seed_e}),NIL,NIL,dec_start(\{seed_e}),(seed : \{bs}),(c : \{bs}),(out : \{bs}))"),
            ),
            rw([thm("sd_account"), @lists.thm("APPEND_NIL")]),
            strip,
            sd_witness(["(seed : \{bs})", "(c : \{bs})", "(out : \{bs})"]),
            arw([]),
          ]),
        ]),
      ),
    ]),
  )
  let s = sd_state
  let res_eof = "sd_write(\{sd_cleared(s)},20,\{eof})"
  let _ = lemma(
    "sd_resumed_raw_rep",
    "∀ state : \{bs}, ∀ v : StreamDecState, ∀ eof : Word[32], sd_raw_rep(state,v) && val(eof) <= 1 → " +
    "sd_running_rep(\{res_eof},v) && LENGTH(\{res_eof}) == LENGTH(state) && " +
    "drop(40960,\{res_eof}) == drop(40960,state) && sd_at(\{res_eof},40) == sd_at(state,40) && " +
    "sd_at(\{res_eof},24) == 0 && sd_at(\{res_eof},12) == sd_at(state,12)",
    seq([
      rw([thm("sd_raw_rep")]),
      strip,
      sd_fact("sd_rep_running", [s, "(v : StreamDecState)"], arw([])),
      sd_fact("sd_started_resume", [s, "(v : StreamDecState)", eof], arw([])),
      @logic.have(
        "40960 <= LENGTH(\{s})",
        seq([@tactics.undisch_tac(tm("sd_rep(\{s},(v : StreamDecState))")), rw([thm("sd_rep")]), strip, arw([])]),
      ),
      sd_fact("sd_raw_entry_phase", [s, eof], @int.asm_arith_tac),
      @logic.have(
        "sd_write(\{res_eof},12,word(sd_at(\{s},12))) == \{res_eof}",
        seq([
          @tactics.mp_tac(at("sd_write_same32", [res_eof, "12"])),
          arw([]),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([@int.asm_arith_tac, rw([])]),
          ),
        ]),
      ),
      @tactics.undisch_tac(
        tm("sd_started(\{s},(v : StreamDecState),sd_write(\{res_eof},12,word(sd_at(\{s},12))),\{eof})"),
      ),
      arw([thm("sd_started"), thm("sd_frame_same")]),
      strip,
      arw([thm("sd_running_rep")]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.undisch_tac(
        tm("sd_account(\{res_eof},(v : StreamDecState),NIL,NIL,v,(seed : \{bs}),(c : \{bs}),(out : \{bs}))"),
      ),
      rw([thm("sd_account"), @lists.thm("APPEND_NIL")]),
      strip,
      sd_witness(["(seed : \{bs})", "(c : \{bs})", "(out : \{bs})"]),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_raw_answer_to_answer",
    "∀ state : \{bs}, ∀ xs_in : \{bs}, ∀ seed : \{bs}, ∀ v : StreamDecState, ∀ chunk : \{bs}, ∀ size : Num, ∀ last : Bool, ∀ rc : Num, ∀ next : \{bs}, ∀ x : \{bs}, ∀ y : \{bs}, " +
    "sd_raw_answer(sd_rep,xs_in,v,chunk,size,last,rc,next,x,y) && " +
    "LENGTH(xs_in) == LENGTH(state) && drop(40960,xs_in) == drop(40960,state) && " +
    "sd_at(xs_in,40) == sd_at(state,40) && sd_at(xs_in,24) == 0 → " +
    "sd_answer(sd_raw_rep,state,seed,v,chunk,size,last,rc,next,x,y) && " +
    "sd_at(next,0) == LENGTH(x) && sd_at(next,4) == LENGTH(y) && " +
    "LENGTH(x) <= LENGTH(chunk) && x == take(LENGTH(x),chunk) && LENGTH(y) <= size && " +
    "LENGTH(next) == LENGTH(state)",
    seq([
      rw([thm("sd_raw_answer"), thm("sd_answer"), thm("sd_frame_same")]),
      strip,
      @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
      arw([]),
      sd_witness(["(t : StreamDecState)"]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
      @tactics.try_tac(@logic.solve(arw([]))),
      strip,
      @tactics.match_mp_tac(thm("sd_raw_rep_live")),
      rw([thm("sd_raw_rep")]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          arw([]),
          seq([@tactics.first_assum(u => @tactics.match_mp_tac(u)), arw([])]),
        ]),
      ),
    ]),
  )
}

///|
/// Shared ops 0..42 reset prefix (parameterized over keep_, sl, dl, cl, fp, rp, labs)
/// proved once and reused across raw, zlib, and gzip active paths.
fn sd_build_raw_reset(ctx : Calls, screen : Piece) -> Piece raise {
  let ins = @basics.dest_list(@wasm.code_of_wat(decoder_manifest.functions[18].wat)).to_array()
  let r_body = sd_entry_context(sd_step_prefix_proto(sd_after_crc_fact))
  let keep_gen = "\{sd_slice_result(1)} == word(0) && !(\{sd_phase_word} == word(10)) && !(\{sd_phase_word} == word(11)) && (keep_ : Bool)"
  let scr_gen = screen.specialize([(keep_gen, "(keep_ : Bool)")])
  let req_gen = sd_after_crc_fact.replace_all(old="(keep_ : Bool)", new="(\{keep_gen})")
  sd_reset(ctx, r_body, ins, scr_gen, req_gen, "active_rst", 43)
}

///|
/// Shared fast 2-factor proof of raw_ops[13:] (post-raw_body suffix for format = 0).
/// Uses an opaque caller frame `f_suf` and opaque post-answer predicate `ans_ok`
/// so every step operates on just 2 `star` factors and 3 pure atoms.
fn sd_build_raw_suffix(ctx : Calls) -> Piece raise {
  let ins = @basics.dest_list(@wasm.code_of_wat(decoder_manifest.functions[18].wat)).to_array()
  let raw_ops = sd_arms(ins[58], 1)
  let p = word("p")
  let code_v = word("code")
  let next_v = "(next : \{bs})"
  let f_suf = "(f_suf : \{rty})"
  let suf_cond = "140 <= LENGTH(\{next_v}) && val(\{p})+LENGTH(\{next_v}) <= 4294967296 && (ans_ok : Bool)"
  let suf_mem = (s_buf : String) => {
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{suf_cond}) && star(pts(val(\{p}),\{s_buf}),\{f_suf}(gs,ms),h)"
  }
  let suf_fp = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{suf_cond}) && \{f_suf}(gs,ms,h)"
  let rp_prop = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "res == \{values([code_v])} && (ans_ok : Bool) && star(pts(val(\{p}),\{next_v}),\{f_suf}(gs,ms),h)"
  let rp_sassn = @logic.body_post("(\{rp_prop})")
  let suf_vars = mod_vars +
    sd_regs.map(r => "∀ \{r} : Word[32], ").join("") +
    "∀ ph_cur : Word[32], ∀ code : Word[32], ∀ next : \{bs}, ∀ f_suf : \{rty}, ∀ ans_ok : Bool, ∀ labs : List[\{@logic.sassn}], "
  let suf_body = tm(
    suf_vars +
    "sl_triple_g(sd_spec(\{inst}),fs,tabs,inst,\{rp_sassn},\{@logic.sa_false},NIL,\{@logic.sa_false},labs)",
  )
  let zeros = Array::make(decoder_manifest.functions[18].locals.length(), "word(0)")
  let regs0 = sd_regs.map(word) + zeros.map(word)
  regs0[11] = word("ph_cur")
  regs0[12] = word("word(0)")
  let regs_r15 = regs0.copy()
  regs_r15[15] = code_v
  let regs_r18 = regs_r15.copy()
  regs_r18[18] = word("word(sd_at(\{next_v},0))")
  let regs_r14 = regs_r18.copy()
  regs_r14[14] = word("word(sd_at(\{next_v},4))")
  let off_vals = [0, 4].map(k => {
    @words.word_reduce_conv(tm("val(\{word("word(\{k})")})"))
  })
  let word_add_0_l = @tactics.prove(
    tm("∀ x : Word[32], word_add(word(0),x) == x"),
    seq([
      gen,
      @simp.pure_once_rewrite_tac(ths([@words.thm("WORD_ADD_SYM")])),
      rw([@words.thm("WORD_ADD_0")]),
    ]),
  )
  let suf_rws = [
      thm("st"),
      thm("star_pure"),
      thm("star_pure_r"),
      thm("sd_room"),
      thm("sd_cell_val"),
      word_add_0_l,
      @words.thm("VAL_WORD_0"),
      @words.thm("WORD_ADD_0"),
      @words.word_reduce_conv(tm("((word(0) : Word[32]) == word(1))")),
      @words.word_reduce_conv(tm("((word(0) : Word[32]) == word(2))")),
      @class.thm("COND_ID"),
      @class.taut(tm("∀ p : Bool, !(!p) == p")),
    ] +
    off_vals
  let guard_rws = suf_rws + [thm("wasm_bool_zero")]
  let s13 = scalar_piece(
    "raw_suf_s15",
    suf_body,
    sd_exp_view(regs0, [code_v], suf_mem(next_v)),
    [raw_ops[13]],
    sd_exp_view(regs_r15, [], suf_mem(next_v)),
    rws=suf_rws,
  )
  let r0_c = ctx.call(suf_body, "header_read", [p, word("word(0)"), next_v, suf_fp], regs_r15)
  let p_r0 = scalar_piece("raw_suf_r0", suf_body, s13.exit_(), raw_ops[14:16].to_owned(), r0_c.entry(), rws=suf_rws, vcs=[@int.asm_arith_tac]).then_(r0_c)
  let s18 = scalar_piece("raw_suf_s18", suf_body, p_r0.exit_(), [raw_ops[17]], sd_exp_view(regs_r18, [], suf_mem(next_v)), rws=suf_rws)
  let r4_c = ctx.call(suf_body, "header_read", [p, word("word(4)"), next_v, suf_fp], regs_r18)
  let p_r4 = scalar_piece("raw_suf_r4", suf_body, s18.exit_(), raw_ops[18:20].to_owned(), r4_c.entry(), rws=suf_rws, vcs=[@int.asm_arith_tac]).then_(r4_c)
  let s14 = scalar_piece("raw_suf_s14", suf_body, p_r4.exit_(), [raw_ops[21]], sd_exp_view(regs_r14, [], suf_mem(next_v)), rws=suf_rws)
  let w0_c = ctx.call(suf_body, "write_at", [p, word("word(0)"), word("word(sd_at(\{next_v},0))"), next_v, suf_fp], regs_r14)
  let p_w0 = scalar_piece("raw_suf_w0", suf_body, s14.exit_(), raw_ops[22:27].to_owned(), w0_c.entry(), rws=suf_rws, vcs=[@int.asm_arith_tac]).then_(w0_c)
  let p_w0_same = scalar_piece(
    "raw_suf_w0_same",
    suf_body,
    p_w0.exit_(),
    [],
    sd_exp_view(regs_r14, [], suf_mem(next_v)),
    rws=suf_rws,
    vcs=[
      seq([
        sd_rw_fact("sd_write_same32", [next_v, "0"], @int.asm_arith_tac),
        @tactics.first_assum(u => @tactics.accept_tac(u)),
      ]),
    ],
  )
  let t_gt0 = "wasm_bool(word_igt(\{regs_r14[14]},word(0)))"
  let cmp_gt0 = scalar_piece("raw_suf_gt0", suf_body, p_w0_same.exit_(), raw_ops[28:31].to_owned(), sd_exp_view(regs_r14, [t_gt0], suf_mem(next_v)), rws=suf_rws)
  let csum_ops = sd_arms(raw_ops[31], 1)
  let csum_state = sd_exp_view(regs_r14, [], suf_mem(next_v))
  let t_fmt1 = "wasm_bool(false)"
  let t_fmt2 = "wasm_bool(false)"
  let csum_cmp1 = scalar_piece("raw_suf_f1", suf_body, csum_state, csum_ops[:3].to_owned(), sd_exp_view(regs_r14, [t_fmt1], suf_mem(next_v)), rws=suf_rws)
  let dead_false = (label : String, ops_d : Array[@kernel.Term]) => {
    let d = sd_dead_to(suf_body, ops_d, csum_state)
    let ca = parts(@kernel.concl(d.safe))
    let ent = sd_step_prove(
      label,
      @bool.mk_imp(
        tm("!(wasm_bool(false) == word(0))"),
        tm("\{state_all}(\{@term_syntax.print_term(csum_state)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(d.entry())})(vs,lc,gs,ms,h)"),
      ),
      rw(guard_rws),
    )
    let e = @bool.undisch(ent)
    Piece::{
      safe: @bool.mp(@bool.ispecl(@list.List(ca[:5].to_owned() + [ca[5], csum_state, ca[6], ca[7], ca[8]]), thm("sl_pre_g")), @bool.conj(e, d.safe)),
      term: @bool.mp(@bool.ispecl(@list.List(ca[1:4].to_owned() + [ca[5], csum_state, ca[6], parts(@kernel.concl(d.term))[5]]), thm("sl_term_pre")), @bool.conj(e, d.term)),
    }
  }
  let else_f1 = sd_arms(csum_ops[3], 2)
  let csum_cmp2 = scalar_piece("raw_suf_f2", suf_body, csum_state, else_f1[:3].to_owned(), sd_exp_view(regs_r14, [t_fmt2], suf_mem(next_v)), rws=suf_rws)
  let if_f2 = branch(else_f1[3], t_fmt2, dead_false("raw_suf_df2", sd_arms(else_f1[3], 1)), scalar_piece("raw_suf_f2n", suf_body, csum_state, sd_arms(else_f1[3], 2), csum_state, rws=suf_rws), csum_state)
  let if_f1 = branch(csum_ops[3], t_fmt1, dead_false("raw_suf_df1", sd_arms(csum_ops[3], 1)), csum_cmp2.then_(if_f2), csum_state)
  let csum_if = branch(raw_ops[31], t_gt0, csum_cmp1.then_(if_f1), scalar_piece("raw_suf_gt0n", suf_body, csum_state, sd_arms(raw_ops[31], 2), csum_state, rws=suf_rws), csum_state)
  let t_ret = "wasm_bool(true)"
  let cmp_ret = scalar_piece("raw_suf_sel", suf_body, csum_if.exit_(), raw_ops[32:37].to_owned(), sd_exp_view(regs_r14, [t_ret], suf_mem(next_v)), rws=suf_rws)
  let ret_get = scalar_piece("raw_suf_rget", suf_body, csum_state, [sd_arms(raw_ops[37], 1)[0]], sd_exp_view(regs_r14, [code_v], suf_mem(next_v)), rws=suf_rws)
  let ret_done = sd_return_with(
    ret_get,
    seq([
      @logic.beta_goal(),
      strip,
      sd_witness(["(NIL : List[Value])", values([code_v])]),
      arw([@lists.thm("APPEND"), @class.thm("ETA_AX")]),
    ]),
  )
  let dead_sel = {
    let d = sd_dead_to(suf_body, sd_arms(raw_ops[37], 2), tm(@logic.sa_false))
    let ca = parts(@kernel.concl(d.safe))
    let ent = sd_step_prove(
      "raw_suf_dead_sel",
      @bool.mk_imp(
        tm("\{t_ret} == word(0)"),
        tm("\{state_all}(\{@term_syntax.print_term(csum_state)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(d.entry())})(vs,lc,gs,ms,h)"),
      ),
      rw(guard_rws),
    )
    let e = @bool.undisch(ent)
    Piece::{
      safe: @bool.mp(@bool.ispecl(@list.List(ca[:5].to_owned() + [ca[5], csum_state, ca[6], ca[7], ca[8]]), thm("sl_pre_g")), @bool.conj(e, d.safe)),
      term: @bool.mp(@bool.ispecl(@list.List(ca[1:4].to_owned() + [ca[5], csum_state, ca[6], parts(@kernel.concl(d.term))[5]]), thm("sl_term_pre")), @bool.conj(e, d.term)),
    }
  }
  let br_ret = branch(raw_ops[37], t_ret, ret_done, dead_sel, tm(@logic.sa_false))
  let dead_tail_raw = sd_dead_to(suf_body, raw_ops[38:].to_owned(), tm(@logic.sa_false))
  s13
  .then_(p_r0)
  .then_(s18)
  .then_(p_r4)
  .then_(s14)
  .then_(p_w0)
  .then_(p_w0_same)
  .then_(cmp_gt0)
  .then_(csum_if)
  .then_(cmp_ret)
  .then_(br_ret)
  .then_(dead_tail_raw)
}

///|
/// Shared straight-line proof of step_body (func 16) for Raw DEFLATE (format = 0),
/// covering both fresh (phase == 1) and resumed (2 <= phase <= 9) live calls.
fn sd_step_raw_body(
  ctx : Calls,
  raw_reset : Piece,
  raw_suf : Piece,
  is_fresh : Bool,
) -> Unit raise {
  let tag = if is_fresh { "raw_fresh" } else { "raw_resumed" }
  let xs = sd_xs
  let input = "(input : \{bs})"
  let dst0 = "(dst0 : \{bs})"
  let ys = "(ys : \{bs})"
  let crc = "(crc : \{bs})"
  let p = word("p")
  let src = word("src")
  let wi = word("i")
  let wn = word("n")
  let dst = word("dst")
  let off = word("off")
  let cap = word("cap")
  let dict = word("dict")
  let has = word("has")
  let table = word("table")
  let eof = word("eof")
  let v = "(v : StreamDecState)"
  let seed = "(seed : \{bs})"
  let ms0 = "(ms0 : Num)"
  let tail_v = "(tail : \{bs})"
  let chunk = "take(val(\{wn}),drop(val(\{wi}),\{input}))"

  let all_cells = (s_buf : String, d_buf : String) => [
    "pts(val(\{p}),\{s_buf})",
    sd_length_cell("p", "word(LENGTH(\{xs}))"),
    "pts(val(\{src}),\{input})",
    sd_length_cell("src", "word(LENGTH(\{input}))"),
    "pts(val(\{dst}),\{d_buf})",
    sd_length_cell("dst", "word(LENGTH(\{dst0}))"),
    "pts(val(\{dict}),\{ys})",
    sd_length_cell("dict", "word(LENGTH(\{ys}))"),
    "pts(val(\{table}),\{crc})",
    sd_length_cell("table", "word(LENGTH(\{crc}))"),
  ]
  let rest_for_checked = (s_buf : String, d_buf : String) => {
    let cs = all_cells(s_buf, d_buf)
    let r = [2, 4, 6, 7, 8].map(k => cs[k])
    region(r).replace_all(old="(fp : \{rty})", new="(" + sd_raw_frame + ")")
  }
  let all_mem = (s_buf : String, d_buf : String, cond : String) => {
    let cs = all_cells(s_buf, d_buf)
    let checked = [0, 1, 3, 5, 9].map(k => cs[k])
    let r = rest_for_checked(s_buf, d_buf)
    sd_keep_frame(cond, checked)
    .replace_all(old="(fp : \{rty})", new="(" + r + ")")
  }
  let extra_vars = (if is_fresh { ["tail : " + bs] } else { [] }) +
    [
      "xs : " + bs,
      "input : " + bs,
      "dst0 : " + bs,
      "ys : " + bs,
      "crc : " + bs,
      "v : StreamDecState",
      "seed : " + bs,
      "ms0 : Num",
      "fp : " + rty,
    ]
  let fresh_cond = "40704 <= LENGTH(\{tail_v}) && \{xs} == APPEND(sd_initial,\{tail_v}) && " +
    "\{v} == dec_start(\{seed}) && \{seed} == (if \{has} == word(0) { (NIL : \{bs}) } else { \{ys} })"
  let resumed_cond = "40960 <= LENGTH(\{xs}) && sd_valid(\{xs}) && 2 <= sd_at(\{xs},12) && sd_at(\{xs},12) <= 9 && sd_raw_rep(\{xs},\{v})"
  let common_req = "LENGTH(\{xs}) < 2147483648 && val(\{p})+LENGTH(\{xs}) <= 4294967296 && val(\{p})+LENGTH(\{xs}) <= \{ms0} && " +
    "LENGTH(\{input}) < 2147483648 && val(\{src})+LENGTH(\{input}) <= 4294967296 && val(\{src})+LENGTH(\{input}) <= \{ms0} && val(\{wi})+val(\{wn}) <= LENGTH(\{input}) && " +
    "LENGTH(\{dst0}) < 2147483648 && val(\{dst})+LENGTH(\{dst0}) <= 4294967296 && val(\{dst})+LENGTH(\{dst0}) <= \{ms0} && val(\{off})+val(\{cap}) <= LENGTH(\{dst0}) && " +
    "LENGTH(\{ys}) < 2147483648 && val(\{dict})+LENGTH(\{ys}) <= 4294967296 && val(\{dict})+LENGTH(\{ys}) <= \{ms0} && " +
    "LENGTH(\{crc}) < 2147483648 && val(\{table})+LENGTH(\{crc}) <= 4294967296 && val(\{eof}) <= 1"
  let base_req = (if is_fresh { fresh_cond } else { resumed_cond }) +
    " && " +
    common_req
  let post_prop = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "∃ code : Word[32], ∃ next : \{bs}, ∃ x : \{bs}, ∃ y : \{bs}, " +
    "res == \{values(["code"])} && " +
    "sd_answer(sd_raw_rep,\{xs},\{seed},\{v},\{chunk},val(\{cap}),val(\{eof}) == 1,val(code),next,x,y) && " +
    "sd_at(next,0) == LENGTH(x) && sd_at(next,4) == LENGTH(y) && " +
    "LENGTH(x) <= val(\{wn}) && x == take(LENGTH(x),\{chunk}) && LENGTH(y) <= val(\{cap}) && " +
    "LENGTH(next) == LENGTH(\{xs}) && (\{all_mem("next", sd_dst_image("(y : \{bs})"), "true")})(gs,ms,h)"
  let pre_prop = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "args == \{values(sd_regs)} && (\{all_mem(xs, dst0, base_req)})(gs,ms,h)"
  let zeros = Array::make(decoder_manifest.functions[18].locals.length(), "word(0)")
  let pre_sassn = @logic.body_pre("(\{pre_prop})", "args", values(zeros))
  let post_sassn = @logic.body_post("(\{post_prop})")
  let all_vars = mod_vars +
    sd_regs.map(r => "∀ \{r} : Word[32], ").join("") +
    extra_vars.map(ev => "∀ \{ev}, ").join("") +
    "∀ args : List[Value], "
  let goal_str = all_vars +
    "sl_triple_g(sd_step_spec(\{inst}),fs,tabs,inst,\{post_sassn},\{pre_sassn},sd_step_body_code,\{post_sassn},[\{post_sassn}])"
  let orig = tm(goal_str)
  let body = arbitrary_labels(orig)
  let a = parts(@basics.strip_forall(body).1)
  let ins = @basics.dest_list(@wasm.code_of_wat(decoder_manifest.functions[18].wat)).to_array()

  // Build sd_spec-level body template for reusing screen & sd_reset & ctx.call!
  let spec_body = {
    let (vs_b, tr_b) = @basics.strip_forall(body)
    let ab = parts(tr_b)
    ab[0] = tm("sd_spec(\{inst})")
    @bool.list_mk_forall(vs_b, @basics.list_mk_icomb("sl_triple_g", @list.List(ab)))
  }

  let regs = sd_regs.map(word) + zeros.map(word)
  let regs_p = regs.copy()
  regs_p[11] = sd_phase_word
  regs_p[12] = sd_fmt_word
  let sl_t = word("word(LENGTH(\{input}))")
  let dl_t = word("word(LENGTH(\{dst0}))")
  let cl_t = word("word(LENGTH(\{crc}))")
  let outer_r = rest_for_checked(xs, dst0)
  let keep_act = "\{sd_slice_result(1)} == word(0) && !(\{sd_phase_word} == word(10)) && !(\{sd_phase_word} == word(11)) && (\{base_req})"
  let full_req = sd_after_crc_fact
    .replace_all(old="(keep_ : Bool)", new="(\{keep_act})")
    .replace_all(old=word("sl"), new=sl_t)
    .replace_all(old=word("dl"), new=dl_t)
    .replace_all(old=word("cl"), new=cl_t)

  // Instantiate shared sd_reset (ops 0..42)!
  // Keep rp and labs abstract during sub_r so substituting fp := outer_r
  // does not rewrite fp inside a[4] (the return postcondition).
  let reset_spec = {
    let sub_r = @list.List([
      (tm(base_req), tm("(keep_ : Bool)")),
      (tm(sl_t), tm(word("sl"))),
      (tm(dl_t), tm(word("dl"))),
      (tm(cl_t), tm(word("cl"))),
      (tm(outer_r), tm("(fp : \{rty})")),
    ])
    let sub_rp = @list.List([
      (a[4], tm("(rp : \{@logic.sassn})")),
      (a[8], tm("(labs : List[\{@logic.sassn}])")),
    ])
    Piece::{
      safe: normal(@kernel.inst_rule(sub_rp, @kernel.inst_rule(sub_r, raw_reset.safe))),
      term: normal(@kernel.inst_rule(sub_rp, @kernel.inst_rule(sub_r, raw_reset.term))),
    }
  }

  // Entry entailment: pre_sassn -> reset_spec.entry()
  let entry_rws = [
    thm("sd_room"),
    thm("sd_gate_size"),
    thm("sd_verdict_correct"),
    thm("sd_verdict_zero"),
    thm("sd_crc_at_call"),
    thm("sd_slices_at_call"),
    thm("sd_cell_val"),
    thm("sd_initial_cells"),
    thm("sd_initial_valid"),
    thm("sd_initial_length"),
    @lists.thm("LENGTH_APPEND"),
    @lists.thm("APPEND"),
    @words.thm("VAL_WORD_0"),
    @class.taut(tm("∀ p : Bool, !(!p) == p")),
  ]
  let entry_entail = sd_step_prove(
    tag + "_entry_entail",
    tm(
      "\{state_all}(\{@term_syntax.print_term(a[5])})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(reset_spec.entry())})(vs,lc,gs,ms,h)",
    ),
    seq([
      @logic.beta_goal(),
      rw([thm("st"), thm("star_pure_r"), @class.thm("ETA_AX")]),
      strip,
      if is_fresh {
        @logic.subst_only("xs")
      } else {
        @tactics.all_tac
      },
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
      @tactics.try_tac(@logic.solve(arw([@lists.thm("APPEND")]))),
      @logic.have(
        "40960 <= LENGTH(\{if is_fresh { "APPEND(sd_initial,\{tail_v})" } else { xs }}) && sd_valid(\{if is_fresh { "APPEND(sd_initial,\{tail_v})" } else { xs }}) && sd_at(\{if is_fresh { "APPEND(sd_initial,\{tail_v})" } else { xs }},24) == 0 && 1 <= sd_at(\{if is_fresh { "APPEND(sd_initial,\{tail_v})" } else { xs }},12) && sd_at(\{if is_fresh { "APPEND(sd_initial,\{tail_v})" } else { xs }},12) <= 9",
        if is_fresh {
          seq([
            arw([
              thm("sd_initial_valid"),
              thm("sd_initial_cells"),
              thm("sd_initial_length"),
              @lists.thm("LENGTH_APPEND"),
            ]),
            @int.asm_arith_tac,
          ])
        } else {
          seq([
            @tactics.undisch_tac(tm("sd_raw_rep(\{xs},\{v})")),
            rw([thm("sd_raw_rep")]),
            strip,
            arw([]),
            @int.asm_arith_tac,
          ])
        },
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths(entry_rws)),
      @tactics.try_tac(
        @tactics.first_x_assum(u => {
          @logic.solve(
            seq([
              @tactics.mp_tac(u),
              @simp.asm_simp_tac(ths(entry_rws)),
              @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
              rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
              @tactics.conv_tac(@words.word_reduce_conv),
              @int.asm_arith_tac,
            ]),
          )
        }),
      ),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.try_tac(@logic.solve(arw(sd_stars() + [@class.thm("ETA_AX")]))),
    ]),
  )
  // Connect a[5] -> reset_spec (ops 0..42)!
  let p0_42 = {
    let sa = parts(@kernel.concl(reset_spec.safe))
    let safe = @bool.mp(
      @bool.ispecl(
        @list.List(sa[:5].to_owned() + [sa[5], a[5], sa[6], sa[7], sa[8]]),
        thm("sl_pre_g"),
      ),
      @bool.conj(entry_entail, reset_spec.safe),
    )
    let term = @bool.mp(
      @bool.ispecl(
        @list.List(
          sa[1:4].to_owned() +
          [sa[5], a[5], sa[6], parts(@kernel.concl(reset_spec.term))[5]],
        ),
        thm("sl_term_pre"),
      ),
      @bool.conj(entry_entail, reset_spec.term),
    )
    Piece::{ safe, term, }
  }

  let off_vals = [0, 4, 12, 20, 24].map(k => {
    @words.word_reduce_conv(tm("val(\{word("word(\{k})")})"))
  })
  let word_add_0_l = @tactics.prove(
    tm("∀ x : Word[32], word_add(word(0),x) == x"),
    seq([
      gen,
      @simp.pure_once_rewrite_tac(ths([@words.thm("WORD_ADD_SYM")])),
      rw([@words.thm("WORD_ADD_0")]),
    ]),
  )
  let word_sub_0_r = @tactics.prove(
    tm("∀ x : Word[32], word_sub(x,word(0)) == x"),
    seq([
      gen,
      rw([
        @equal.gsym(@words.thm("VAL_EQ")),
        @words.thm("VAL_WORD_SUB_CASES"),
        @words.thm("VAL_WORD_0"),
      ]),
      @int.asm_arith_tac,
    ]),
  )
  let base_rws = [
      thm("st"),
      thm("star_pure"),
      thm("star_pure_r"),
    ] +
    off_vals +
    [
      thm("sd_room"),
      thm("sd_and_wasm"),
      thm("sd_cell_val"),
      word_add_0_l,
      @words.thm("VAL_WORD_0"),
      @words.thm("WORD_ADD_0"),
      word_sub_0_r,
      @words.word_reduce_conv(tm("((word(0) : Word[32]) == word(1))")),
      @words.word_reduce_conv(tm("((word(0) : Word[32]) == word(2))")),
      @class.thm("COND_ID"),
      @class.taut(tm("∀ p : Bool, !(!p) == p")),
    ]
  let guard_rws = base_rws + [thm("sd_star_frame_pure"), thm("wasm_bool_zero")]
  let mem_p = (s_buf : String, d_buf : String, cond : String) => {
    all_mem(s_buf, d_buf, cond)
  }
  let fp_omit_p = (d_buf : String, cond : String) => {
    let cs = all_cells(xs, d_buf)
    let keep_c = [1, 2, 3, 4, 5, 6, 7, 8, 9].map(k => cs[k])
    let r = region(keep_c).replace_all(old="(fp : \{rty})", new="(" + sd_raw_frame + ")")
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{cond}) && (\{r})(gs,ms,h)"
  }
  let fp_omit_seed = (cond : String) => {
    let cs = all_cells(xs, dst0)
    let keep_c = [1, 2, 3, 4, 5, 8, 9].map(k => cs[k])
    let r = region(keep_c).replace_all(old="(fp : \{rty})", new="(" + sd_raw_frame + ")")
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{cond}) && (\{r})(gs,ms,h)"
  }

  // Ops 43..46: write_at(p, 20, eof) -> xs_eof
  let xs_eff = if is_fresh { "APPEND(sd_initial,\{tail_v})" } else { xs }
  let xs_eof_eff = "sd_write(\{sd_cleared(xs_eff)},20,\{eof})"
  let subst_xs = if is_fresh { @logic.subst_only("xs") } else { @tactics.all_tac }
  let xs_cl = sd_cleared(xs)
  let xs_eof = "sd_write(\{xs_cl},20,\{eof})"
  let w20_call = ctx.call(
    spec_body,
    "write_at",
    [p, word("word(20)"), eof, xs_cl, fp_omit_p(dst0, full_req)],
    regs_p,
  )
  let p43_46 = scalar_piece(
    tag + "_w20",
    spec_body,
    p0_42.exit_(),
    ins[43:46].to_owned(),
    w20_call.entry(),
    rws=base_rws,
    vcs=[seq([subst_xs, @tactics.mp_tac(at("sd_clear_length", [xs_eff])), @int.asm_arith_tac])],
  ).then_(w20_call)

  // Ops 47..50: phase 1 (fresh) vs phase 2..9 (resumed)
  let t_ph1 = "wasm_bool(\{sd_phase_word} == word(1))"
  let cmp_ph1 = scalar_piece(
    tag + "_cmp1",
    spec_body,
    p43_46.exit_(),
    ins[47:50].to_owned(),
    sd_exp_view(regs_p, [t_ph1], mem_p(xs_eof, dst0, full_req)),
    rws=base_rws,
  )
  let (cur_xs, cur_ph, regs_after50, p50) = if is_fresh {
    let arm1 = sd_arms(ins[50], 1)
    let get_has = scalar_piece(
      tag + "_has",
      spec_body,
      sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req)),
      [arm1[0]],
      sd_exp_view(regs_p, [has], mem_p(xs_eof, dst0, full_req)),
      rws=base_rws,
    )
    let seeded_xs = sd_dict_written().replace_all(old=xs, new=xs_eof)
    let seed_call = ctx.call(
      spec_body,
      "seed_ring",
      [p, dict, xs_eof, ys, fp_omit_seed(full_req)],
      regs_p,
    )
    let seed_yes = scalar_piece(
      tag + "_seed_prep",
      spec_body,
      sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req)),
      sd_arms(arm1[1], 1)[:2].to_owned(),
      seed_call.entry(),
      rws=base_rws + [thm("sd_star_frame_pure")],
      vcs=[
        seq([
          subst_xs,
          @logic.have(
            "LENGTH(\{xs_eff}) == 256+LENGTH(\{tail_v})",
            rw([@lists.thm("LENGTH_APPEND"), thm("sd_initial_length")]),
          ),
          sd_fact("sd_raw_entry_phase", [xs_eff, eof], @int.asm_arith_tac),
          @int.asm_arith_tac,
        ]),
      ],
    ).then_(seed_call)
    let seed_no = scalar_piece(
      tag + "_seed_skip",
      spec_body,
      sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req)),
      sd_arms(arm1[1], 2),
      sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req)),
      rws=base_rws,
    )
    let xs_d = "(if \{has} == word(0) { \{xs_eof} } else { \{seeded_xs} })"
    let seed_if = branch(
      arm1[1],
      has,
      seed_yes,
      seed_no,
      sd_exp_view(regs_p, [], mem_p(xs_d, dst0, full_req)),
    )
    let regs_p2 = regs_p.copy()
    regs_p2[11] = word("word(2)")
    let w12_call = ctx.call(
      spec_body,
      "write_at",
      [p, word("word(12)"), word("word(2)"), xs_d, fp_omit_p(dst0, full_req)],
      regs_p2,
    )
    let w12_p = scalar_piece(
      tag + "_w12",
      spec_body,
      seed_if.exit_(),
      arm1[2:6].to_owned(),
      w12_call.entry(),
      rws=base_rws,
      vcs=[
        seq([
          subst_xs,
          @logic.have(
            "40960 <= LENGTH(\{xs_eff})",
            seq([
              @tactics.mp_tac(at("sd_initial_length", [])),
              arw([@lists.thm("LENGTH_APPEND")]),
              @int.asm_arith_tac,
            ]),
          ),
          sd_fact("sd_raw_entry_phase", [xs_eff, eof], @int.asm_arith_tac),
          sd_fact("sd_dict_written", [xs_eof_eff, ys], @int.asm_arith_tac),
          sd_fact("sd_write_view", [sd_dict_after(xs_eof_eff), "56", sd_dict_k], @int.asm_arith_tac),
          sd_fact("sd_write_view", ["sd_write(\{sd_dict_after(xs_eof_eff)},56,\{sd_dict_k})", "60", word(sd_dict_pos)], @int.asm_arith_tac),
          @class.cond_cases_tac,
          @int.asm_arith_tac,
        ]),
      ],
    ).then_(w12_call)
    let yes50 = get_has.then_(seed_if).then_(w12_p)
    let xs_p2 = "sd_write(\{xs_d},12,word(2))"
    let post50 = sd_exp_view(regs_p2, [], mem_p(xs_p2, dst0, full_req))
    let no50_dead = {
      let d = sd_dead_to(spec_body, sd_arms(ins[50], 2), post50)
      let ca = parts(@kernel.concl(d.safe))
      let pre50 = sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req))
      let entail = sd_step_prove(
        tag + "_no50_dead",
        @bool.mk_imp(
          tm("\{t_ph1} == word(0)"),
          tm(
            "\{state_all}(\{@term_syntax.print_term(pre50)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(d.entry())})(vs,lc,gs,ms,h)",
          ),
        ),
        seq([
          @logic.beta_goal(),
          rw(guard_rws),
          strip,
          @tactics.undisch_tac(tm("!(\{sd_phase_word} == word(1))")),
          arw([thm("sd_initial_cells")]),
        ]),
      )
      let e = @bool.undisch(entail)
      Piece::{
        safe: @bool.mp(
          @bool.ispecl(
            @list.List(ca[:5].to_owned() + [ca[5], pre50, ca[6], ca[7], ca[8]]),
            thm("sl_pre_g"),
          ),
          @bool.conj(e, d.safe),
        ),
        term: @bool.mp(
          @bool.ispecl(
            @list.List(
              ca[1:4].to_owned() +
              [ca[5], pre50, ca[6], parts(@kernel.concl(d.term))[5]],
            ),
            thm("sl_term_pre"),
          ),
          @bool.conj(e, d.term),
        ),
      }
    }
    (xs_p2, word("word(2)"), regs_p2, branch(ins[50], t_ph1, yes50, no50_dead, post50))
  } else {
    let post50 = sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req))
    let yes50_dead = sd_dead_to(spec_body, sd_arms(ins[50], 1), post50)
    // no50: skip 12..14 and skip 15..20 -> local.get 11 -> local.set 11
    let no50_ops = sd_arms(ins[50], 2)
    let t_1214 = "word_and(wasm_bool(word_ile(\{sd_phase_word},word(14))),wasm_bool(word_ige(\{sd_phase_word},word(12))))"
    let cmp_1214 = scalar_piece(
      tag + "_cmp1214",
      spec_body,
      sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req)),
      no50_ops[:7].to_owned(),
      sd_exp_view(regs_p, [t_1214], mem_p(xs_eof, dst0, full_req)),
      rws=base_rws,
    )
    let no_1214_ops = sd_arms(no50_ops[7], 2)
    let t_1520 = "word_and(wasm_bool(word_ile(\{sd_phase_word},word(20))),wasm_bool(word_ige(\{sd_phase_word},word(15))))"
    let cmp_1520 = scalar_piece(
      tag + "_cmp1520",
      spec_body,
      sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req)),
      no_1214_ops[:7].to_owned(),
      sd_exp_view(regs_p, [t_1520], mem_p(xs_eof, dst0, full_req)),
      rws=base_rws,
    )
    let res_ph = sd_exp_view(regs_p, [sd_phase_word], mem_p(xs_eof, dst0, full_req))
    let range_rws = base_rws +
      [
        @words.thm("WORD_ILE"),
        @words.thm("WORD_IGE"),
        @words.thm("ival"),
        @words.thm("DIMINDEX_32"),
      ]
    let dead_range = (
      ops_arm : Array[@kernel.Term],
      guard_t : String,
      lo : Int32,
    ) => {
      let dead = sd_dead_to(spec_body, ops_arm, res_ph)
      let ca = parts(@kernel.concl(dead.safe))
      let entail = sd_step_prove(
        tag + "_dead_range_\{lo}",
        @bool.mk_imp(
          tm("!(\{guard_t} == word(0))"),
          tm(
            "\{state_all}(\{@term_syntax.print_term(sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req)))})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(dead.entry())})(vs,lc,gs,ms,h)",
          ),
        ),
        seq([
          @logic.beta_goal(),
          rw(guard_rws),
          strip,
          @logic.have(
            "word_ige(\{sd_phase_word},word(\{lo})) == (\{lo} <= sd_at(\{xs},12))",
            seq([
              rw([@words.thm("WORD_IGE"), @words.thm("ival"), @words.thm("DIMINDEX_32"), thm("sd_cell_val")]),
              @tactics.conv_tac(@words.word_reduce_conv),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
              @class.cond_cases_tac,
              @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
              @int.asm_arith_tac,
            ]),
          ),
          @tactics.undisch_tac(tm("word_ige(\{sd_phase_word},word(\{lo}))")),
          arw([]),
          @int.asm_arith_tac,
        ]),
      )
      let e = @bool.undisch(entail)
      Piece::{
        safe: @bool.mp(
          @bool.ispecl(
            @list.List(ca[:5].to_owned() + [ca[5], sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req)), ca[6], ca[7], ca[8]]),
            thm("sl_pre_g"),
          ),
          @bool.conj(e, dead.safe),
        ),
        term: @bool.mp(
          @bool.ispecl(
            @list.List(ca[1:4].to_owned() + [ca[5], sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req)), ca[6], parts(@kernel.concl(dead.term))[5]]),
            thm("sl_term_pre"),
          ),
          @bool.conj(e, dead.term),
        ),
      }
    }
    ignore(range_rws)
    let y1520 = dead_range(sd_arms(no_1214_ops[7], 1), t_1520, 15)
    let n1520 = scalar_piece(
      tag + "_get11",
      spec_body,
      sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req)),
      sd_arms(no_1214_ops[7], 2),
      res_ph,
      rws=base_rws,
    )
    let if1520 = cmp_1520.then_(branch(no_1214_ops[7], t_1520, y1520, n1520, res_ph))
    let y1214 = dead_range(sd_arms(no50_ops[7], 1), t_1214, 12)
    let if1214 = cmp_1214.then_(branch(no50_ops[7], t_1214, y1214, if1520, res_ph))
    let set11 = scalar_piece(
      tag + "_set11",
      spec_body,
      if1214.exit_(),
      [no50_ops[8]],
      post50,
      rws=base_rws,
    )
    let no50 = if1214.then_(set11)
    let yes50_guard = {
      let ca = parts(@kernel.concl(yes50_dead.safe))
      let entail = sd_step_prove(
        tag + "_yes50_guard",
        @bool.mk_imp(
          tm("!(\{t_ph1} == word(0))"),
          tm(
            "\{state_all}(\{@term_syntax.print_term(sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req)))})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(yes50_dead.entry())})(vs,lc,gs,ms,h)",
          ),
        ),
        seq([
          @logic.beta_goal(),
          rw(guard_rws),
          strip,
          @tactics.undisch_tac(tm("\{sd_phase_word} == word(1)")),
          rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
          @tactics.conv_tac(@words.word_reduce_conv),
          @int.asm_arith_tac,
        ]),
      )
      let e = @bool.undisch(entail)
      Piece::{
        safe: @bool.mp(
          @bool.ispecl(
            @list.List(ca[:5].to_owned() + [ca[5], sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req)), ca[6], ca[7], ca[8]]),
            thm("sl_pre_g"),
          ),
          @bool.conj(e, yes50_dead.safe),
        ),
        term: @bool.mp(
          @bool.ispecl(
            @list.List(ca[1:4].to_owned() + [ca[5], sd_exp_view(regs_p, [], mem_p(xs_eof, dst0, full_req)), ca[6], parts(@kernel.concl(yes50_dead.term))[5]]),
            thm("sl_term_pre"),
          ),
          @bool.conj(e, yes50_dead.term),
        ),
      }
    }
    (xs_eof, sd_phase_word, regs_p, branch(ins[50], t_ph1, yes50_guard, no50, post50))
  }
  let p0_50 = sd_lift_piece(p0_42.then_(p43_46).then_(cmp_ph1).then_(p50))

  // === Now under sd_step_spec(inst): ops 51..65 (raw_body + return) ===
  let t_29 = "word_and(wasm_bool(word_ile(\{cur_ph},word(9))),wasm_bool(word_ige(\{cur_ph},word(2))))"
  let cmp_29 = sd_step_scalar(
    tag + "_cmp29",
    body,
    p0_50.exit_(),
    ins[51:58].to_owned(),
    sd_exp_view(regs_after50, [t_29], mem_p(cur_xs, dst0, full_req)),
    rws=base_rws,
  )
  let raw_ops = sd_arms(ins[58], 1)
  let fp_raw = {
    let cs = all_cells(cur_xs, dst0)
    let rest7 = [1, 3, 5, 6, 7, 8, 9].map(k => cs[k])
    sd_keep_frame(full_req, rest7)
  }
  let raw_call = sd_call_raw(
    body,
    [
      p, src, wi, wn, dst, off, cap, eof,
      cur_xs, input, dst0, v, ms0, fp_raw,
    ],
    regs_after50,
  )
  let raw_prep = sd_step_scalar(
    tag + "_raw_prep",
    body,
    sd_exp_view(regs_after50, [], mem_p(cur_xs, dst0, full_req)),
    raw_ops[:12].to_owned(),
    raw_call.entry(),
    rws=base_rws + [thm("sd_raw_pre"), @lists.thm("LENGTH"), @lists.thm("APPEND"), @arith.thm("ADD_CLAUSES"), thm("bulk_join")],
    vcs=[
      seq([
        @tactics.first_x_assum(u => {
          let hd = @basics.strip_comb(@kernel.concl(u)).0
          if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
            @tactics.strip_assume_tac(
              @simp.rewrite_rule(
                ths([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]),
              )(u),
            )
          } else {
            @tactics.no_tac
          }
        }),
        subst_xs,
        @tactics.try_tac(@tactics.exists_tac(tm(values(sd_raw_regs)))),
        rw([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
        @tactics.try_tac(@logic.solve(arw([@class.thm("ETA_AX")]))),
        @tactics.try_tac(
          @logic.solve(
            seq([
              @tactics.first_x_assum(u => {
                let hd = @basics.strip_comb(@kernel.concl(u)).0
                if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                  @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
                } else {
                  @tactics.no_tac
                }
              }),
              rw(sd_stars()),
              @tactics.first_assum(u => @tactics.accept_tac(u)),
            ]),
          ),
        ),
        if is_fresh {
          seq([
            sd_fact("sd_fresh_raw_rep", [tail_v, ys, has, eof], arw([])),
            @logic.have(
              "LENGTH(\{cur_xs.replace_all(old=xs, new=xs_eff)}) == LENGTH(\{xs_eff}) && 40960 <= LENGTH(\{xs_eff})",
              seq([
                @logic.have(
                  "LENGTH(\{xs_eff}) == 256+LENGTH(\{tail_v})",
                  rw([@lists.thm("LENGTH_APPEND"), thm("sd_initial_length")]),
                ),
                arw([]),
                @int.asm_arith_tac,
              ]),
            ),
            @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
            arw([@class.thm("ETA_AX")]),
          ])
        } else {
          seq([
            sd_fact("sd_resumed_raw_rep", [xs, v, eof], arw([])),
            @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
            arw([@class.thm("ETA_AX")]),
          ])
        },
      ]),
    ],
  )
  let raw_called = sd_step_then(raw_prep, raw_call)

  // Post-raw_body (ops 13..37 of raw_ops): instantiate shared 2-factor `raw_suf`!
  let code_v = word("code")
  let next_v = "(next : \{bs})"
  let x_v = "(x : \{bs})"
  let y_v = "(y : \{bs})"
  let dst_y = sd_dst_image(y_v)
  let rest9_y = {
    let cs = all_cells(xs, dst_y)
    let keep_c = [1, 2, 3, 4, 5, 6, 7, 8, 9].map(k => cs[k])
    region(keep_c).replace_all(old="(fp : \{rty})", new="(" + sd_raw_frame + ")")
  }
  let ans_ok_str = "sd_answer(sd_raw_rep,\{xs},\{seed},\{v},\{chunk},val(\{cap}),val(\{eof}) == 1,val(\{code_v}),\{next_v},\{x_v},\{y_v}) && " +
    "sd_at(\{next_v},0) == LENGTH(\{x_v}) && sd_at(\{next_v},4) == LENGTH(\{y_v}) && " +
    "LENGTH(\{x_v}) <= val(\{wn}) && \{x_v} == take(LENGTH(\{x_v}),\{chunk}) && LENGTH(\{y_v}) <= val(\{cap}) && " +
    "LENGTH(\{next_v}) == LENGTH(\{xs})"
  let suf_inst = {
    let sub_s = @list.List([
      (tm(cur_ph), tm(word("ph_cur"))),
      (tm(ans_ok_str), tm("(ans_ok : Bool)")),
      (tm(rest9_y), tm("(f_suf : \{rty})")),
    ])
    Piece::{
      safe: normal(@kernel.inst_rule(sub_s, raw_suf.safe)),
      term: normal(@kernel.inst_rule(sub_s, raw_suf.term)),
    }
  }
  let suf_rp_upgraded = {
    let sa = parts(@kernel.concl(suf_inst.safe))
    let rp_entail = sd_step_prove(
      tag + "_rp_entail",
      tm(
        "\{state_all}(\{@term_syntax.print_term(sa[4])})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(a[4])})(vs,lc,gs,ms,h)",
      ),
      seq([
        @logic.beta_goal(),
        rw([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]),
        strip,
        sd_witness([code_v, next_v, x_v, y_v]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
        @tactics.try_tac(@logic.solve(arw([]))),
        @tactics.first_x_assum(u => {
          let hd = @basics.strip_comb(@kernel.concl(u)).0
          if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
            @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
          } else {
            @tactics.no_tac
          }
        }),
        rw(sd_stars()),
        @tactics.first_assum(u => @tactics.accept_tac(u)),
      ]),
    )
    let safe = normal(
      @bool.mp(
        @bool.ispecl(
          @list.List(sa[:4].to_owned() + [sa[4], a[4], sa[5], sa[6], sa[7], sa[8]]),
          thm("sl_conseq_ret_g"),
        ),
        @bool.conj(rp_entail, suf_inst.safe),
      ),
    )
    Piece::{ safe, term: suf_inst.term, }
  }
  let suf_packed = sd_lift_piece(
    sd_pack_ex(suf_rp_upgraded, [tm(code_v), tm(next_v), tm(x_v), tm(y_v)]),
  )
  // Bridge raw_called.exit_() (sd_raw_post) -> suf_packed.entry()!
  let bridge_entail = sd_step_prove(
    tag + "_bridge_entail",
    tm(
      "\{state_all}(\{@term_syntax.print_term(raw_called.exit_())})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(suf_packed.entry())})(vs,lc,gs,ms,h)",
    ),
    seq([
      @logic.beta_goal(),
      rw([thm("sd_raw_post"), thm("st"), thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @lists.thm("APPEND"), @class.thm("ETA_AX")]),
      strip,
      sd_witness([code_v, next_v, x_v, y_v]),
      @logic.have(
        "LENGTH(\{cur_xs}) == LENGTH(\{xs}) && drop(40960,\{cur_xs}) == drop(40960,\{xs}) && sd_at(\{cur_xs},40) == sd_at(\{xs},40) && sd_at(\{cur_xs},24) == 0 && sd_at(\{xs},24) == 0 && 40960 <= LENGTH(\{xs})",
        if is_fresh {
          seq([
            @logic.subst_only("xs"),
            sd_fact("sd_fresh_raw_rep", [tail_v, ys, has, eof], arw([])),
            @logic.have("LENGTH(\{xs_eff}) == 256+LENGTH(\{tail_v})", rw([@lists.thm("LENGTH_APPEND"), thm("sd_initial_length")])),
            arw([thm("sd_initial_cells")]),
            @int.asm_arith_tac,
          ])
        } else {
          seq([
            sd_fact("sd_resumed_raw_rep", [xs, v, eof], arw([])),
            @tactics.undisch_tac(tm("sd_raw_rep(\{xs},\{v})")),
            rw([thm("sd_raw_rep")]),
            strip,
            arw([]),
          ])
        },
      ),
      @logic.split_conjs(),
      sd_fact(
        "sd_raw_answer_to_answer",
        [xs, cur_xs, seed, v, chunk, "val(\{cap})", "val(\{eof}) == 1", "val(\{code_v})", next_v, x_v, y_v],
        arw([]),
      ),
      @logic.have(
        "LENGTH(\{chunk}) == val(\{wn})",
        seq([
          @logic.have("val(\{wi}) <= LENGTH(\{input})", @int.asm_arith_tac),
          @logic.have(
            "val(\{wn}) <= LENGTH(drop(val(\{wi}),\{input}))",
            seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
          ),
          @simp.asm_simp_tac(ths([thm("length_take")])),
        ]),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
      @tactics.try_tac(@logic.solve(arw([]))),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.first_x_assum(u => {
              let hd = @basics.strip_comb(@kernel.concl(u)).0
              if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
              } else {
                @tactics.no_tac
              }
            }),
            rw(sd_stars()),
            @tactics.first_assum(u => @tactics.accept_tac(u)),
          ]),
        ),
      ),
    ]),
  )
  let suf_from_raw = {
    let sa = parts(@kernel.concl(suf_packed.safe))
    let safe = @bool.mp(
      @bool.ispecl(
        @list.List(sa[:5].to_owned() + [sa[5], raw_called.exit_(), sa[6], sa[7], sa[8]]),
        thm("sl_pre_g"),
      ),
      @bool.conj(bridge_entail, suf_packed.safe),
    )
    let term = @bool.mp(
      @bool.ispecl(
        @list.List(
          sa[1:4].to_owned() +
          [sa[5], raw_called.exit_(), sa[6], parts(@kernel.concl(suf_packed.term))[5]],
        ),
        thm("sl_term_pre"),
      ),
      @bool.conj(bridge_entail, suf_packed.term),
    )
    Piece::{ safe, term, }
  }
  let yes58 = sd_step_then(raw_called, suf_from_raw)
  let no58_dead = {
    let d = sd_dead_to(body, sd_arms(ins[58], 2), tm(@logic.sa_false))
    let ca = parts(@kernel.concl(d.safe))
    let pre58 = sd_exp_view(regs_after50, [], mem_p(cur_xs, dst0, full_req))
    let ent = sd_step_prove(
      tag + "_no58_dead",
      @bool.mk_imp(
        tm("\{t_29} == word(0)"),
        tm("\{state_all}(\{@term_syntax.print_term(pre58)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(d.entry())})(vs,lc,gs,ms,h)"),
      ),
      seq([
        @logic.beta_goal(),
        rw(guard_rws),
        strip,
        @tactics.undisch_tac(tm("!(word_ile(\{cur_ph},word(9)) && word_ige(\{cur_ph},word(2)))")),
        rw([@words.thm("WORD_ILE"), @words.thm("WORD_IGE"), @words.thm("ival"), @words.thm("DIMINDEX_32"), thm("sd_cell_val")]),
        @tactics.conv_tac(@words.word_reduce_conv),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @tactics.repeat_tac(seq([@class.cond_cases_tac, @tactics.try_tac(@logic.solve(@int.asm_arith_tac))])),
        @int.asm_arith_tac,
      ]),
    )
    let e = @bool.undisch(ent)
    Piece::{
      safe: @bool.mp(@bool.ispecl(@list.List(ca[:5].to_owned() + [ca[5], pre58, ca[6], ca[7], ca[8]]), thm("sl_pre_g")), @bool.conj(e, d.safe)),
      term: @bool.mp(@bool.ispecl(@list.List(ca[1:4].to_owned() + [ca[5], pre58, ca[6], parts(@kernel.concl(d.term))[5]]), thm("sl_term_pre")), @bool.conj(e, d.term)),
    }
  }
  let br58 = sd_step_branch(ins[58], t_29, yes58, no58_dead, tm(@logic.sa_false))
  let dead_trailer = sd_dead_to(body, ins[59:].to_owned(), a[7])
  let full = sd_step_then(sd_step_then(p0_50, cmp_29), sd_step_then(br58, dead_trailer))

  // Instantiate labels -> [post_sassn] and fold sd_step_body_code, record total!
  let orig_a = parts(@basics.strip_forall(orig).1)
  let safe_closed = @kernel.inst_rule(@list.List([(orig_a[8], a[8])]), full.safe)
  let safe_th = lemma(
    "sd_step_" + tag + "_native",
    goal_str,
    seq([
      gen,
      @simp.pure_rewrite_tac(ths([thm("sd_step_body_code")])),
      @logic.beta_goal(),
      @tactics.accept_tac(normal(safe_closed)),
    ]),
    kind="lemma",
  )
  let t = parts(@kernel.concl(full.term))
  t[3] = orig_a[5]
  t[4] = orig_a[6]
  let folded = @equal.conv_rule(
    @equal.rator_conv(@equal.rand_conv(_ => @equal.sym(thm("sd_step_body_code")))),
    full.term,
  )
  let exact = @kernel.eq_mp(
    @equal.sym(sd_beta()(@basics.list_mk_icomb("sl_term", @list.List(t)))),
    normal(folded),
  )
  let (vars, _) = @basics.strip_forall(orig)
  let step_ok = sd_step_ok_hyp()
  let table = @kernel.assume_rule(tm(native_fact))
  let ok_proved = @bool.mp(@bool.spec_all(thm("sd_step_specs_ok")), table)
  let exact_clean = @bool.prove_hyp(ok_proved, exact)
  let tot = @logic.total_g(@bool.specl(vars, safe_th), exact_clean)
  let claim = @bool.genl(
    vars,
    @bool.disch(@kernel.concl(table), tot),
  )
  assert_true(@kernel.hyp(claim).is_empty(), msg=tag + "_body_total")
  @logic.record("sd_step_" + tag + "_body_total", claim, kind="lemma")
  ignore(step_ok)
}

///|
/// Lift the two raw active body totals through export 14 (`inflate_step`) and
/// prove `sd_active(sd_raw_rep)`, `inflate_step_total`, and
/// `stream_decode_chunk_invariance`.
fn sd_prove_raw_active(ctx : Calls, screen : Piece) -> Unit raise {
  sd_step_spec_rules()
  sd_step_math_rules()
  let raw_reset = sd_build_raw_reset(ctx, screen)
  let raw_suf = sd_build_raw_suffix(ctx)
  sd_step_raw_body(ctx, raw_reset, raw_suf, true)
  sd_step_raw_body(ctx, raw_reset, raw_suf, false)
  let env = ["(fs : List[Cl])", "s_tabs((s : Wstore))", inst]
  let regs = sd_regs.map(word)
  let g = "sd_step_spec(\{inst})"
  let args = values(sd_regs)
  let input_cells = sd_cells(sd_control_data(sd_state))
  let chunk = "(chunk : \{bs})"
  let seed = "(seed : \{bs})"
  let v = "(v : StreamDecState)"
  let post = "(post : \{sd_cont})"
  let out = "APPEND(take(val(\{word("off")}),(dst0 : \{bs})),APPEND((y : \{bs}),drop(val(\{word("off")})+LENGTH((y : \{bs})),dst0)))"
  let payload = "∃ next : \{bs}, ∃ x : \{bs}, ∃ y : \{bs}, \{post}(val((status : Word[32])),next,x,y) && " +
    "sd_at(next,0) == LENGTH(x) && sd_at(next,4) == LENGTH(y) && LENGTH(x) <= val(\{word("n")}) && x == take(LENGTH(x),\{chunk}) && LENGTH(y) <= val(\{word("cap")}) && " +
    "LENGTH(next) == LENGTH(\{sd_state}) && (rs : \{regions}) == \{sd_buffers("next", out)}"
  let result_pred = "(status : Word[32]) => (rs : \{regions}) => \{payload}"
  let unfold = [
    thm("sd_image_cells"),
    thm("region_cons"),
    thm("sd_star_frame_pure"),
    thm("star_pure"),
    thm("star_pure_r"),
    @equal.gsym(thm("star_assoc")),
    @class.thm("ETA_AX"),
    @pair.thm("FST"),
    @pair.thm("SND"),
  ]
  let stars = sd_stars() + [thm("region_cons"), @pair.thm("FST"), @pair.thm("SND")]

  let lift_case = (is_fresh : Bool) => {
    let tag = if is_fresh { "raw_fresh" } else { "raw_resumed" }
    let table = @kernel.assume_rule(tm(native_fact))
    let specs = @bool.mp(at("sd_step_specs_ok", env), table)
    let params = sd_regs.map(word) +
      (if is_fresh { ["(tail : \{bs})"] } else { [] }) +
      [
        sd_state,
        "(input : \{bs})",
        "(dst0 : \{bs})",
        "(data : \{bs})",
        "(crc : \{bs})",
        v,
        seed,
        "mem_length(\{sd_memory})",
        sd_heap_frame,
        "(args : List[Value])",
      ]
    let native = at("sd_step_" + tag + "_body_total", env + params)
    let total = @bool.mp(native, table)
    let body = @bool.gen(tm("(args : List[Value])"), total)
    let cost = @kernel.rand(@kernel.concl(total))
    let sa_pre = parts(@kernel.concl(total))[5]
    let sa_post = parts(@kernel.concl(total))[7]
    // Extract P from body_pre(P, args, zeros): (\vs lc gs ms h. vs == NIL && lc == APPEND(args, zeros) && P(args, gs, ms, h))
    // Extract Q from body_post(Q): (\vs lc gs ms h. Q(vs, gs, ms, h))
    // Even simpler: use the exact fprop from total's pre/post!
    let p_body = @basics.strip_abs(sa_pre).1
    let p_conj = @basics.conjuncts(p_body).to_array()
    let p_app = p_conj[p_conj.length() - 1]
    // p_app is P(args, gs, ms, h) -> rator^4(p_app) is P, whose body is `args == regs && mem(gs, ms, h)`!
    let p_fprop = @kernel.rator(@kernel.rator(@kernel.rator(@kernel.rator(p_app))))
    let p_mem = @basics.dest_conj(@basics.strip_abs(p_fprop).1).1
    let p_rty = @kernel.rator(@kernel.rator(@kernel.rator(p_mem)))
    let q_app = @basics.strip_abs(sa_post).1
    let q_fprop = @kernel.rator(@kernel.rator(@kernel.rator(@kernel.rator(q_app))))
    let forward = normal(
      @bool.ispecl(
        @list.List(([g] + env + regs).map(tm) + [p_rty, q_fprop, cost]),
        thm("sd_step_forward_total"),
      ),
    )
    let need = sd_fields(
      @kernel.assume_rule(@basics.dest_imp(@kernel.concl(forward)).0),
    )
    let arity = @tactics.prove(@kernel.concl(need[2]), arity_tac())
    let load = sd_accept(forward, [specs, table, arity, normal(body)])
    let call = sd_spec_at(load, [
      @logic.sa_false,
      "(NIL : List[\{@logic.sassn}])",
      "(vs0 : List[Value])",
      "f_locs((f : Wframe))",
    ])
    let (safe, term) = @bool.conj_pair(
      @simp.pure_rewrite_rule(ths([thm("sl_total_g")]))(call),
    )
    let fields = parts(@kernel.concl(safe))
    let budget = @term_syntax.print_term(@kernel.rand(@kernel.concl(term)))
    let rule = at("sd_call_adequacy", [
      "16",
      env[0],
      inst,
      "(s : Wstore)",
      "(f : Wframe)",
      "(j : Num)",
      "(outside : \{heap})",
      "(vs0 : List[Value])",
      args,
      input_cells,
      result_pred,
      budget,
    ])
    let pre_tac = seq([
      rw([thm("sd_before")] + unfold),
      rw(stars),
      strip,
      @tactics.exists_tac(tm(args)),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
      @tactics.try_tac(@logic.solve(arw([]))),
      @tactics.try_tac(@logic.solve(arw(stars))),
    ])
    let post_tac = seq([
      rw([thm("sd_after")] + unfold),
      rw(stars),
      strip,
      @tactics.try_tac(@logic.solve(arw([]))),
      sd_witness(["(code : Word[32])", sd_cells(sd_live_cells("(next : \{bs})", "(y : \{bs})"))]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
      @tactics.try_tac(@logic.solve(arw([]))),
      @tactics.try_tac(
        @logic.solve(
          seq([
            rw(unfold),
            rw(stars),
            @tactics.first_assum(u => @tactics.accept_tac(u)),
          ]),
        ),
      ),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @logic.beta_goal(),
            sd_witness(["(next : \{bs})", "(x : \{bs})", "(y : \{bs})"]),
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(
              @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
            ),
            @tactics.try_tac(
              @logic.solve(
                seq([
                  @tactics.first_assum(u => @tactics.match_mp_tac(u)),
                  @tactics.undisch_tac(tm("(chunk : \{bs}) == take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))")),
                  @tactics.undisch_tac(tm("(size : Num) == val(\{word("cap")})")),
                  @tactics.undisch_tac(tm("(last : Bool) == (val(\{word("eof")}) == 1)")),
                  @tactics.disch_then(u3 => {
                    @tactics.disch_then(u2 => {
                      @tactics.disch_then(u1 => {
                        seq([
                          rw([u1, u2, u3]),
                          @tactics.first_assum(u => @tactics.accept_tac(u)),
                        ])
                      })
                    })
                  }),
                ]),
              ),
            ),
            @tactics.try_tac(
              @logic.solve(
                seq([
                  @tactics.undisch_tac(tm("(chunk : \{bs}) == take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))")),
                  @tactics.disch_then(u1 => {
                    seq([rw([u1]), @tactics.first_assum(u => @tactics.accept_tac(u))])
                  }),
                ]),
              ),
            ),
            @tactics.try_tac(
              @logic.solve(
                seq([
                  sd_fact("sd_dst_length", ["(dst0 : \{bs})", word("off"), word("cap"), "(y : \{bs})"], arw([])),
                  @tactics.undisch_tac(tm("LENGTH((next : \{bs})) == LENGTH(\{sd_state})")),
                  @tactics.disch_then(u_len => {
                    @tactics.first_x_assum(u_dst => rw([u_len, u_dst]))
                  }),
                ]),
              ),
            ),
            arw([]),
            @tactics.try_tac(
              @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
            ),
          ]),
        ),
      ),
      arw(stars),
    ])
    let safety = seq([
      @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
      @tactics.exists_tac(tm(g)),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @tactics.accept_tac(specs),
          seq([
            @tactics.match_mp_tac(thm("sl_conseq_g")),
            @tactics.exists_tac(fields[5]),
            @tactics.exists_tac(fields[7]),
            @tactics.exists_tac(fields[8]),
            @tactics.thenl(
              @tactics.repeat_tac(@tactics.conj_tac),
              @list.List([
                pre_tac,
                @tactics.accept_tac(safe),
                post_tac,
                @tactics.refl_tac,
                seq([rw([@lists.thm("LENGTH")]), strip, @int.asm_arith_tac]),
              ]),
            ),
          ]),
        ]),
      ),
    ])
    let termination = seq([
      @tactics.match_mp_tac(thm("sl_term_pre")),
      @tactics.exists_tac(fields[5]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([pre_tac, @tactics.accept_tac(term)]),
      ),
    ])
    seq([
      sd_fact(
        "sd_borrowed_ranges",
        [sd_memory, "(outside : \{heap})", "(rest : \{regions})"] +
        sd_borrowed.map(pr => word(pr.0)) +
        sd_borrowed.map(pr => "(\{pr.1} : \{bs})"),
        arw([]),
      ),
      @tactics.exists_tac(@kernel.rand(@kernel.concl(term))),
      @tactics.conv_tac(@simp.rewr_conv(thm("sd_execution"))),
      @tactics.match_mp_tac(rule),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          safety,
          @tactics.thenl(@tactics.conj_tac, @list.List([termination, arw([])])),
        ]),
      ),
    ])
  }

  let active_raw = lemma(
    "sd_active_raw",
    "sd_active(sd_raw_rep)",
    seq([
      rw([thm("sd_active"), thm("sd_live"), thm("sd_call")]),
      gen,
      @tactics.thenl(
        @tactics.disch_then(@tactics.strip_assume_tac),
        @list.List([
          seq([
            gen,
            @tactics.disch_then(@tactics.strip_assume_tac),
            @logic.have(
              "sd_at(\{sd_state},12) == 1",
              arw([thm("sd_initial_cells")]),
            ),
            @logic.have(
              "\{seed} == (if \{word("has")} == word(0) { (NIL : \{bs}) } else { (data : \{bs}) })",
              seq([@tactics.first_assum(u => @tactics.match_mp_tac(u)), arw([])]),
            ),
            lift_case(true),
          ]),
          seq([
            gen,
            @tactics.disch_then(@tactics.strip_assume_tac),
            lift_case(false),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let step_thm = lemma(
    "inflate_step_total",
    "sd_controls && (∃ rep : \{sd_rep}, sd_active(rep))",
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @tactics.accept_tac(thm("sd_controls_total")),
        seq([
          @tactics.exists_tac(tm("(sd_raw_rep : \{sd_rep})")),
          @tactics.accept_tac(active_raw),
        ]),
      ]),
    ),
    kind="theorem",
    doc="The inflate_step export terminates on all control paths (Short, BadState, ShortCrc, BadSlices, Done, Failed) and all active raw DEFLATE continuations.",
  )
  let chunk_inv = @bool.mp(thm("sd_chunk_from_step"), step_thm)
  assert_true(@kernel.hyp(chunk_inv).is_empty())
  @logic.record(
    "stream_decode_chunk_invariance",
    chunk_inv,
    kind="theorem",
    doc="Unconditional initialization and raw DEFLATE streaming chunk-invariance theorem across arbitrary finite chunkings and positive output capacities.",
  )
  sd_prove_framed_active(ctx, raw_reset)
}

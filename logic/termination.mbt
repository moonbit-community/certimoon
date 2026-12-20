// Bounds count WasmCert reductions, including administrative steps. The
// quantifier in the successor clause ranges over *all* possible successors.
// In particular this does not require determinism (e.g. memory.grow).

///|
let cfg_ty = "(Wstore,Wframe,List[Einstr])"

///|
let term_mod = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "

///|
let term_state = "∀ s : Wstore, ∀ f : Wframe, ∀ es : List[Einstr], "

///|
let term_next = "∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], "

///|
let term_start = "APPEND(MAP(v_to_e,vs),MAP(Basic,bs))"

///|
fn term_rw(xs : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.rewrite_tac(ths(xs))
}

///|
fn term_asm(xs : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_rewrite_tac(ths(xs))
}

///|
fn term_at(th : @kernel.Thm, xs : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(xs.map(tm)), th)
}

///|
fn term_split(parts : Array[@tactics.Tactic]) -> @tactics.Tactic {
  @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(parts))
}

///|
fn prove_termination() -> Unit raise {
  let step = "reduce(FST(c),FST(SND(c)),SND(SND(c)),FST(d),FST(SND(d)),SND(SND(d)))"
  def(
    "irreducible",
    "irreducible((c : \{cfg_ty})) == (∀ d : \{cfg_ty}, !\{step})",
  )
  def(
    "bounded",
    "bounded(0,(c : \{cfg_ty})) == irreducible(c) && bounded(SUC(n),c) == (∀ d : \{cfg_ty}, \{step} → bounded(n,d))",
    doc="A bound covers every possible successor, including all choices made by nondeterministic instructions. A configuration with no successor needs zero reductions.",
  )
  def(
    "run_k",
    "run_k((c : \{cfg_ty}),0,(e : \{cfg_ty})) == (c == e) && run_k(c,SUC(k),e) == (∃ d : \{cfg_ty}, \{step} && run_k(d,k,e))",
    doc="Exactly k applications of WasmCert reduce. A run may end before reaching a final configuration.",
  )
  let bd = thm("bounded")
  let irr = thm("irreducible")
  let run = thm("run_k")
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let pairs = [
    @pair.thm("FORALL_PAIR_THM"),
    @pair.thm("EXISTS_PAIR_THM"),
    @pair.thm("FST"),
    @pair.thm("SND"),
  ]
  let _ = lemma(
    "irreducible_eq",
    "\{term_state}irreducible((s,f,es)) == (\{term_next}!reduce(s,f,es,s2,f2,es2))",
    term_rw([irr] + pairs),
  )
  let _ = lemma(
    "bounded_suc",
    "∀ n : Num, \{term_state}bounded(SUC(n),(s,f,es)) == (\{term_next}reduce(s,f,es,s2,f2,es2) → bounded(n,(s2,f2,es2)))",
    term_rw([bd] + pairs),
  )
  let _ = lemma(
    "bounded_zero",
    "\{term_state}bounded(0,(s,f,es)) == (\{term_next}!reduce(s,f,es,s2,f2,es2))",
    term_rw([bd, thm("irreducible_eq")]),
  )
  let cases = (v : String) => {
    @tactics.struct_cases_tac(
      @bool.spec(tm("(\{v} : Num)"), @nums.thm("num_CASES")),
    )
  }
  let _ = lemma(
    "bounded_mono",
    "∀ m : Num, ∀ n : Num, ∀ c : \{cfg_ty}, m <= n && bounded(m,c) → bounded(n,c)",
    seq([
      @nums.induct_tac,
      @tactics.gen_tac,
      cases("n"),
      term_rw([
        bd,
        irr,
        @arith.thm("LE_SUC"),
        @bool.conjunct1(@arith.thm("LE")),
        @nums.thm("NOT_SUC"),
      ]),
      @meson.asm_meson_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "bounded_run_k",
    "∀ b : Num, ∀ k : Num, ∀ c : \{cfg_ty}, ∀ e : \{cfg_ty}, bounded(b,c) && run_k(c,k,e) → k <= b",
    seq([
      @nums.induct_tac,
      @tactics.gen_tac,
      cases("k"),
      term_rw([run, bd, irr, @arith.thm("LE_SUC"), @arith.thm("LE_0")]),
      @meson.asm_meson_tac(ths([])),
    ]),
  )
  let trans = @wasm.thm("reduce_trans_rules")
  let _ = lemma(
    "run_k_trans",
    "∀ k : Num, ∀ c : \{cfg_ty}, ∀ e : \{cfg_ty}, run_k(c,k,e) → reduce_trans(c,e)",
    seq([
      @nums.induct_tac,
      term_rw([run] + pairs),
      strip,
      subst_vars(),
      @meson.asm_meson_tac(ths([trans])),
    ]),
  )
  let extend_run = @tactics.prove(
    tm(
      "∀ c : \{cfg_ty}, ∀ d : \{cfg_ty}, ∀ e : \{cfg_ty}, \{step} && reduce_trans(d,e) → reduce_trans(c,e)",
    ),
    seq([term_rw(pairs), @tactics.match_accept_tac(@bool.conjunct2(trans))]),
  )
  let _ = lemma(
    "bounded_terminates",
    "∀ b : Num, ∀ c : \{cfg_ty}, bounded(b,c) → (∃ e : \{cfg_ty}, reduce_trans(c,e) && irreducible(e))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([term_rw([bd]), @meson.meson_tac(ths([@bool.conjunct1(trans)]))]),
        seq([
          gen,
          term_rw([bd]),
          @tactics.disch_tac,
          @tactics.thenl(
            @class.asm_cases_tac(tm("irreducible((c : \{cfg_ty}))")),
            @list.List([
              seq([
                @tactics.exists_tac(tm("(c : \{cfg_ty})")),
                term_asm([@bool.conjunct1(trans)]),
              ]),
              seq([
                @tactics.first_x_assum(th => @tactics.mp_tac(th)),
                term_rw([irr]),
                @meson.asm_meson_tac(ths([extend_run, irr])),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "bounded_adequate",
    "∀ b : Num, ∀ c : \{cfg_ty}, ∀ ok : (\{cfg_ty}) -> Bool, bounded(b,c) && (∀ e : \{cfg_ty}, reduce_trans(c,e) && irreducible(e) → ok(e)) → (∀ k : Num, ∀ e : \{cfg_ty}, run_k(c,k,e) → k <= b) && (∃ e : \{cfg_ty}, reduce_trans(c,e) && ok(e)) && (∀ e : \{cfg_ty}, reduce_trans(c,e) && irreducible(e) → ok(e))",
    seq([
      strip,
      @meson.asm_meson_tac(
        ths([thm("bounded_run_k"), thm("bounded_terminates")]),
      ),
    ]),
    kind="theorem",
    doc="For a bounded configuration it suffices to establish the result on reachable irreducible states. The same bound covers every finite run, and a result exists.",
  )
}

///|
let term_asserts = "∀ q : \{assn}, ∀ l : List[\{assn}], ∀ rq : \{assn}, "

///|
let term_specs = "(∀ n : Num, specs_ok(n,G,fs,tabs,inst))"

///|
let term_fr = "∀ fr : \{hprop}, ∀ s : Wstore, ∀ f : Wframe, ∀ vs : List[Value], "

///|
let term_pre = "keep(fs,tabs,inst,lift(p,fr),s,f,vs)"

///|
fn term_safe(q : String, ls : String, rq : String, es : String) -> String {
  let keep = "keep(fs,tabs,inst)"
  let lifts = "MAP(\{keep},MAP((x : \{sassn}) => lift(x,fr),\{ls}))"
  "(∀ n : Num, safer(n,s,f,\{es},\{keep}(lift(\{q},fr)),\{lifts},\{keep}(lift(\{rq},fr))))"
}

///|
/// The step-index in safer is independent of the bound. Instantiate it
/// *after* following the run, so even the last step gets its postcondition.
fn prove_term_adequacy() -> Unit raise {
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let safer = thm("safer")
  let _ = lemma(
    "safer_step",
    "∀ n : Num, \{term_state}\{term_asserts}\{term_next}safer(SUC(n),s,f,es,q,l,rq) && reduce(s,f,es,s2,f2,es2) → safer(n,s2,f2,es2,q,l,rq)",
    seq([
      term_rw([safer]),
      strip,
      subst_vars(),
      @meson.asm_meson_tac(
        ths([@wasm.thm("reduce_not_vals"), thm("return_stuck")]),
      ),
    ]),
  )
  let _ = lemma(
    "safer_run",
    "∀ c : \{cfg_ty}, ∀ d : \{cfg_ty}, reduce_trans(c,d) → (\{term_asserts}(∀ n : Num, safer(n,FST(c),FST(SND(c)),SND(SND(c)),q,l,rq)) → (∀ n : Num, safer(n,FST(d),FST(SND(d)),SND(SND(d)),q,l,rq)))",
    seq([
      @tactics.match_mp_tac(@wasm.thm("reduce_trans_induct")),
      beta_goal(),
      term_rw([@pair.thm("FST"), @pair.thm("SND")]),
      strip,
      @meson.asm_meson_tac(ths([thm("safer_step")])),
    ]),
  )
  let safe_at = "(\{term_state}\{term_asserts}\{term_next}(∀ n : Num, safer(n,s,f,es,q,l,rq)) && reduce_trans((s,f,es),(s2,f2,es2))"
  let _ = lemma(
    "safer_reached",
    "\{safe_at} → (∀ n : Num, safer(n,s2,f2,es2,q,l,rq)))",
    seq([
      strip,
      @tactics.mp_tac(
        term_at(thm("safer_run"), [
          "((s : Wstore),(f : Wframe),(es : List[Einstr]))", "((s2 : Wstore),(f2 : Wframe),(es2 : List[Einstr]))",
        ]),
      ),
      term_asm([@pair.thm("FST"), @pair.thm("SND")]),
      @meson.asm_meson_tac(ths([])),
    ]),
  )
  let reached = term_at(thm("safer_reached"), [
    "(s : Wstore)",
    "(f : Wframe)",
    "(es : List[Einstr])",
    "(q : \{assn})",
    "(l : List[\{assn}])",
    "(rq : \{assn})",
    "(s2 : Wstore)",
    "(f2 : Wframe)",
    "(es2 : List[Einstr])",
  ])
  let _ = lemma(
    "safer_adequate",
    "\{safe_at} && irreducible((s2,f2,es2)) → (∃ vs : List[Value], es2 == MAP(v_to_e,vs) && q(s2,f2,vs)) || (∃ i : Num, ∃ vs : List[Value], ∃ lh : Lholed, i < LENGTH(l) && es2 == lfill(lh,APPEND(MAP(v_to_e,vs),[Basic(Br(i + lh_depth(lh)))])) && EL(i,l,s2,f2,vs)) || (∃ vs : List[Value], ∃ lh : Lholed, es2 == lfill(lh,APPEND(MAP(v_to_e,vs),[Basic(Return)])) && rq(s2,f2,vs)))",
    seq([
      gen,
      term_rw([thm("irreducible_eq")]),
      strip,
      @tactics.mp_tac(reached),
      term_asm([]),
      @tactics.disch_then(th => @tactics.mp_tac(@bool.spec(tm("SUC(0)"), th))),
      term_rw([safer]),
      @meson.asm_meson_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "safer_values",
    "\{term_state}\{term_asserts}∀ s2 : Wstore, ∀ f2 : Wframe, ∀ vs : List[Value], (∀ n : Num, safer(n,s,f,es,q,l,rq)) && reduce_trans((s,f,es),(s2,f2,MAP(v_to_e,vs))) → q(s2,f2,vs)",
    seq([
      gen,
      @tactics.disch_then(th => {
        @tactics.mp_tac(
          @bool.spec(tm("SUC(0)"), @drule.match_mp(thm("safer_reached"))(th)),
        )
      }),
      term_rw([safer, @wasm.thm("reduce_not_vals"), thm("map_v_to_e_inj")]),
      strip,
      subst_vars(),
      @meson.asm_meson_tac(
        ths([@wasm.thm("all_vals_map"), thm("br_not_vals"), thm("ret_not_vals")]),
      ),
    ]),
  )
  // At a branch the holed context can absorb a stack prefix. For a
  // parameterless loop the asserted argument list must be empty.
  let _ = lemma(
    "safer_back_edge",
    "\{term_state}∀ q : \{assn}, ∀ lb : \{assn}, ∀ l : List[\{assn}], ∀ rq : \{assn}, ∀ s2 : Wstore, ∀ f2 : Wframe, ∀ hole : Lholed, (∀ n : Num, safer(n,s,f,es,q,CONS(lb,l),rq)) && reduce_trans((s,f,es),(s2,f2,lfill(hole,APPEND(MAP(v_to_e,NIL),[Basic(Br(lh_depth(hole)))])))) → (∃ vs : List[Value], lb(s2,f2,vs))",
    seq([
      gen,
      @tactics.disch_then(th => {
        @tactics.mp_tac(
          @bool.spec(tm("SUC(0)"), @drule.match_mp(thm("safer_reached"))(th)),
        )
      }),
      term_rw([safer]),
      @tactics.thenl(
        strip,
        @list.List([
          @meson.asm_meson_tac(
            ths([thm("br_not_vals"), @wasm.thm("all_vals_map")]),
          ),
          seq([
            @tactics.first_assum(th => {
              @tactics.strip_assume_tac(@drule.match_mp(thm("br_unique"))(th))
            }),
            have("(i : Num) == 0", @int.asm_arith_tac),
            subst_vars(),
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(ths([@lists.thm("EL"), @lists.thm("HD")])),
            ),
            @meson.asm_meson_tac(ths([])),
          ]),
          @meson.asm_meson_tac(ths([thm("br_ret_distinct")])),
          @meson.asm_meson_tac(ths([thm("br_stuck"), @arith.thm("LE_REFL")])),
        ]),
      ),
    ]),
  )
  def(
    "no_trap_run",
    "no_trap_run((c : \{cfg_ty})) == (∀ s2 : Wstore, ∀ f2 : Wframe, !reduce_trans(c,(s2,f2,[Trap])))",
  )
  let _ = lemma(
    "safer_no_trap",
    "\{term_state}\{term_asserts}(∀ n : Num, safer(n,s,f,es,q,l,rq)) → no_trap_run((s,f,es))",
    seq([
      term_rw([thm("no_trap_run")]),
      strip,
      forward2(thm("safer_reached")),
      @tactics.disch_then(th => @tactics.mp_tac(@bool.spec(tm("SUC(0)"), th))),
      term_rw([thm("safer_trap")]),
    ]),
  )
  let mod_args = "(fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),(inst : Inst)"
  def(
    "sl_term",
    "sl_term(\{mod_args},(p : \{sassn}),(bs : List[B_e]),(b : Num)) == (\{term_fr}\{term_pre} → bounded(b,(s,f,\{term_start})))",
    doc="The bound holds for every state satisfying the precondition and every disjoint heap frame. Branches and returns stop at the boundary of the fragment.",
  )
  def(
    "sl_total_g",
    "sl_total_g((G : \{specs_ty}),\{mod_args},(rp : \{sassn}),(p : \{sassn}),(bs : List[B_e]),(q : \{sassn}),(ls : List[\{sassn}]),(b : Num)) == (sl_triple_g(G,fs,tabs,inst,rp,p,bs,q,ls) && sl_term(fs,tabs,inst,p,bs,b))",
    doc="Pair an existing safety triple with a reduction bound for the same precondition and code. The step index used for safety remains independent of the bound.",
  )
  let _ = lemma(
    "sl_open_safe",
    "\{env_vars()}∀ p : \{sassn}, ∀ bs : List[B_e], ∀ q : \{sassn}, ∀ ls : List[\{sassn}], \{term_fr}\{term_specs} && \{triple_g("p","bs","q","ls")} && \{term_pre} → \{term_safe("q","ls","rp",term_start)}",
    seq([
      term_rw([thm("sl_triple_g")]),
      strip,
      @tactics.first_assum(th => @tactics.match_mp_tac(th)),
      term_asm([]),
    ]),
  )
}

///|
fn prove_term_whole() -> Unit raise {
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let args = [
    "(fs : List[Cl])",
    "(tabs : List[(Tab_t,List[V_ref])])",
    "(inst : Inst)",
    "(p : \{sassn})",
    "(bs : List[B_e])",
    "(q : \{sassn})",
  ]
  let start = [
    "(j : Num)", "(s : Wstore)", "(f : Wframe)", "(vs : List[Value])",
  ]
  let end = ["(s2 : Wstore)", "(f2 : Wframe)", "(es2 : List[Einstr])"]
  let vars = term_mod +
    "∀ p : \{sassn}, ∀ bs : List[B_e], ∀ b : Num, ∀ j : Num, ∀ s : Wstore, ∀ f : Wframe, ∀ vs : List[Value], "
  let pre = "s_funcs(s) == fs && s_tabs(s) == tabs && f_inst(f) == inst && smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s,f) && p(vs,f_locs(f),gvals(s,f),mem_length(EL(j,s_mems(s))),heap_of(EL(j,s_mems(s))))"
  let _ = lemma(
    "sl_term_whole",
    "\{vars}sl_term(fs,tabs,inst,p,bs,b) && \{pre} → bounded(b,(s,f,\{term_start}))",
    seq([
      term_rw([thm("sl_term")]),
      strip,
      @tactics.first_x_assum(th => @tactics.match_mp_tac(th)),
      @tactics.exists_tac(tm("emp")),
      term_asm([thm("keep"), thm("lift_emp")]),
      @tactics.exists_tac(tm("(j : Num)")),
      term_asm([]),
    ]),
  )
  let post = "∃ vs2 : List[Value], es2 == MAP(v_to_e,vs2) && s_funcs(s2) == fs && s_tabs(s2) == tabs && f_inst(f2) == inst && j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) && (q : \{sassn})(vs2,f_locs(f2),gvals(s2,f2),mem_length(EL(j,s_mems(s2))),heap_of(EL(j,s_mems(s2))))"
  let rules = [
    @pair.thm("FORALL_PAIR_THM"),
    @pair.thm("EXISTS_PAIR_THM"),
    @pair.thm("FST"),
    @pair.thm("SND"),
  ]
  let stop = @tactics.prove(
    tm(
      "\{term_state}∀ ok : Bool, irreducible((s,f,es)) && (ok || (∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], reduce(s,f,es,s2,f2,es2))) → ok",
    ),
    seq([term_rw([thm("irreducible_eq")]), @meson.meson_tac(ths([]))]),
  )
  let pred = "(Wstore,Wframe,List[Einstr]) -> Bool"
  let ok = "ok(s2,f2,es2)"
  let progress = "(\{term_next}reduce_trans(c,(s2,f2,es2)) → \{ok} || (∃ s3 : Wstore, ∃ f3 : Wframe, ∃ es3 : List[Einstr], reduce(s2,f2,es2,s3,f3,es3)))"
  let final_ok = "(\{term_next}reduce_trans(c,(s2,f2,es2)) && irreducible((s2,f2,es2)) → \{ok})"
  let total = term_at(thm("bounded_adequate"), [
    "(b : Num)",
    "(c : \{cfg_ty})",
    "(d : \{cfg_ty}) => (ok : \{pred})(FST(d),FST(SND(d)),SND(SND(d)))",
  ])
  let _ = lemma(
    "bounded_progress",
    "∀ b : Num, ∀ c : \{cfg_ty}, ∀ ok : \{pred}, bounded(b,c) && \{progress} → (∀ k : Num, ∀ out : \{cfg_ty}, run_k(c,k,out) → k <= b) && (∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], reduce_trans(c,(s2,f2,es2)) && \{ok}) && \{final_ok}",
    seq([
      gen,
      term_rw(rules),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.mp_tac(total),
      beta_goal(),
      term_rw(rules),
      @tactics.disch_then(th => @tactics.match_mp_tac(th)),
      term_asm([]),
      @meson.asm_meson_tac(ths([stop])),
    ]),
  )
  let whole = term_at(thm("bounded_progress"), [
    "(b : Num)",
    "((s : Wstore),(f : Wframe),APPEND(MAP(v_to_e,(vs : List[Value])),MAP(Basic,(bs : List[B_e]))))",
    "(s2 : Wstore) => (f2 : Wframe) => (es2 : List[Einstr]) => \{post}",
  ])
  let _ = lemma(
    "sl_total_adequate_whole",
    "\{vars}∀ q : \{sassn}, sl_triple_m(fs,tabs,inst,p,bs,q,NIL) && \{pre} && bounded(b,(s,f,\{term_start})) → (∀ k : Num, ∀ out : \{cfg_ty}, run_k((s,f,\{term_start}),k,out) → k <= b) && (∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], reduce_trans((s,f,\{term_start}),(s2,f2,es2)) && (\{post})) && (\{term_next}reduce_trans((s,f,\{term_start}),(s2,f2,es2)) && irreducible((s2,f2,es2)) → (\{post}))",
    seq([
      term_intro(),
      @tactics.mp_tac(whole),
      beta_goal(),
      @tactics.disch_then(th => @tactics.match_mp_tac(th)),
      term_asm([]),
      @tactics.x_gen_tac(tm(end[0])),
      @tactics.x_gen_tac(tm(end[1])),
      @tactics.x_gen_tac(tm(end[2])),
      strip,
      @tactics.match_mp_tac(
        term_at(thm("sl_triple_m_adequate_whole"), args + start + end),
      ),
      term_asm([]),
    ]),
  )
}

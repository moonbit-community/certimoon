// Close the body against the actual native take, pop, and push closures.
// Only take appears in the ambient specs: helper calls were already closed.

///|
fn prove_tlsf_take_module() -> Unit raise {
  let w = w32
  let lw = "List[\{w}]"
  let ht = "(\{w}) -> \{w}"
  let bt = "(Num) -> (Num) -> \{lw}"
  let ft = "(List[Value], List[Value], Num, \{heap}) -> Bool"
  let gt = "(Num, \{ft}, \{ft}) -> Bool"
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let rw = (xs : Array[@kernel.Thm]) => @simp.rewrite_tac(ths(xs))
  let arw = (xs : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(ths(xs))
  let strip = @tactics.disch_then(th => @tactics.strip_assume_tac(th))
  let same = seq([gen, beta_goal(), strip, arw([])])
  let i = (x : String) => "V_num(ConstInt32((\{x} : \{w})))"
  let params = "(d : \{w}), (s : \{w}), (lim : Num), (top : \{w}), (xs : \{lw}), (hd : \{ht}), (fl : \{w}), (sb : (Num) -> \{w}), (bl : \{bt}), (before : \{heap}), (fp : \{rty})"
  let pv = "∀ s : \{w}, ∀ lim : Num, ∀ top : \{w}, ∀ xs : \{lw}, ∀ hd : \{ht}, ∀ fl : \{w}, ∀ sb : (Num) -> \{w}, ∀ bl : \{bt}, ∀ before : \{heap}, ∀ fp : \{rty}"
  let p = "tlsf_take_pre(\{params})"
  let q = "tlsf_take_post(\{params})"
  let zeros = "[\{i("word(0)")}, \{i("word(0)")}, \{i("word(0)")}, \{i("word(0)")}, \{i("word(0)")}]"
  let bp = body_pre(p, "(args : List[Value])", zeros)
  let bq = body_post(q)
  let popnative = "EL(sfunc_ind((inst : Inst), (pop : Num)), (fs : List[Cl])) == Func_native(inst, Tf([T_num(T_i32)], NIL), [T_num(T_i32), T_num(T_i32), T_num(T_i32), T_num(T_i32)], tlsf_pop_code((d : \{w})))"
  let pushnative = "EL(sfunc_ind((inst : Inst), (push : Num)), (fs : List[Cl])) == Func_native(inst, Tf([T_num(T_i32)], [T_num(T_i32)]), [T_num(T_i32), T_num(T_i32), T_num(T_i32)], tlsf_push_code((d : \{w})))"
  let env = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, ∀ d : \{w}, ∀ pop : Num, ∀ push : Num"
  let focused = inst(thm("tlsf_take_body_focused"), [
    "(G : \{gt})",
    "(fs : List[Cl])",
    "(tabs : List[(Tab_t, List[V_ref])])",
    "(inst : Inst)",
    "(d : \{w})",
    "(pop : Num)",
    "(push : Num)",
    "(s : \{w})",
    "(lim : Num)",
    "(top : \{w})",
    "(xs : \{lw})",
    "(hd : \{ht})",
    "(fl : \{w})",
    "(sb : (Num) -> \{w})",
    "(bl : \{bt})",
    "(before : \{heap})",
    "(fp : \{rty})",
  ])
  let fparts = args_of(
    @basics.dest_imp(@kernel.concl(focused)).1,
    "sl_triple_g",
    9,
  ).unwrap()
  let facts = "tlsf_physical_ok((d : \{w}), (lim : Num), (top : \{w}), (xs : \{lw}), (hd : \{ht})) && tlsf_bins_match((xs : \{lw}), (hd : \{ht}), (bl : \{bt})) && tlsf_tables_sync((fl : \{w}), (sb : (Num) -> \{w}), (bl : \{bt}))"
  let pure = "16 <= val((s : \{w})) && val(s) <= 4160749568 && \{facts}"
  let pp = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{pure}) && (\{show(fparts[5])})(vs,lc,gs,ms,h)"
  let pre = seq([
    gen,
    beta_goal(),
    rw([thm("tlsf_take_pre"), thm("st"), @lists.thm("APPEND")]),
    strip,
    subst_vars(),
    arw([@lists.thm("APPEND")]),
    @tactics.mp_tac(
      inst(thm("tlsf_large_facts_frame"), [
        "(d : \{w})",
        "(lim : Num)",
        "(top : \{w})",
        "(xs : \{lw})",
        "(hd : \{ht})",
        "(fl : \{w})",
        "(sb : (Num) -> \{w})",
        "(bl : \{bt})",
        "(fp : \{rty})((gs : List[Value]), (lim : Num))",
        "(before : \{heap})",
      ]),
    ),
    @meson.asm_meson_tac(ths([])),
  ])
  let _ = lemma(
    "tlsf_take_body",
    "∀ G : \{gt}, \{env}, \{pv}, ∀ args : List[Value], \{popnative} && \{pushnative} → sl_triple_g(G,fs,tabs,inst,\{bq},\{bp},tlsf_take_code(d,pop,push),\{bq},[\{bq}])",
    () => {
      seq([
        gen,
        strip,
        @tactics.match_mp_tac(thm("sl_conseq_g")),
        @tactics.exists_tac(tm(pp)),
        @tactics.exists_tac(tm(bq)),
        @tactics.exists_tac(tm("[\{bq}]")),
        rw([]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            solve(pre),
            solve(
              seq([
                @tactics.match_mp_tac(thm("sl_pure_g")),
                strip,
                rw([@class.thm("ETA_AX")]),
                @tactics.match_mp_tac(
                  @simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(focused),
                ),
                arw([]),
              ]),
            ),
            solve(same),
          ]),
        ),
      ])
    },
  )
  let spec = "tlsf_take_spec((inst : Inst),(d : \{w}),(pop : Num),(push : Num),(take_idx : Num))"
  def(
    "tlsf_take_spec",
    "\{spec}((a : Num),(P : \{ft}),(Q : \{ft})) == (a == sfunc_ind(inst,take_idx) && (∃ s : \{w}, ∃ lim : Num, ∃ top : \{w}, ∃ xs : \{lw}, ∃ hd : \{ht}, ∃ fl : \{w}, ∃ sb : (Num) -> \{w}, ∃ bl : \{bt}, ∃ before : \{heap}, ∃ fp : \{rty}, P == \{p} && Q == \{q}))",
  )
  let spec_call = lemma(
    "tlsf_take_spec_call",
    "∀ inst : Inst, ∀ d : \{w}, ∀ pop : Num, ∀ push : Num, ∀ take_idx : Num, \{pv}, \{spec}(sfunc_ind(inst,take_idx),\{p},\{q})",
    () => {
      seq([
        gen,
        rw([thm("tlsf_take_spec")]),
        seq(
          [
            "(s : \{w})",
            "(lim : Num)",
            "(top : \{w})",
            "(xs : \{lw})",
            "(hd : \{ht})",
            "(fl : \{w})",
            "(sb : (Num) -> \{w})",
            "(bl : \{bt})",
            "(before : \{heap})",
            "(fp : \{rty})",
          ].map(x => @tactics.exists_tac(tm(x))),
        ),
        rw([]),
      ])
    },
  )
  let take_ts = "[T_num(T_i32),T_num(T_i32),T_num(T_i32),T_num(T_i32),T_num(T_i32)]"
  let takenative = "EL(sfunc_ind((inst : Inst),(take_idx : Num)),(fs : List[Cl])) == Func_native(inst,Tf([T_num(T_i32)],[T_num(T_i32)]),\{take_ts},tlsf_take_code((d : \{w}),(pop : Num),(push : Num)))"
  let natives = "\{takenative} && \{popnative} && \{pushnative}"
  let specs = lemma(
    "tlsf_take_specs",
    "\{env}, ∀ take_idx : Num, \{natives} → (∀ k : Num, specs_ok(k,\{spec},fs,tabs,inst))",
    () => {
      seq([
        gen,
        strip,
        @tactics.match_mp_tac(thm("sl_funs_g")),
        gen,
        rw([thm("tlsf_take_spec")]),
        strip,
        subst_vars(),
        seq(
          [
            "[T_num(T_i32)]",
            "[T_num(T_i32)]",
            take_ts,
            "tlsf_take_code((d : \{w}),(pop : Num),(push : Num))",
            zeros,
          ].map(x => @tactics.exists_tac(tm(x))),
        ),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            solve(arw([])),
            solve(
              seq([
                rw([
                  @wasm.thm("n_zeros"),
                  @wasm.thm("bitzero"),
                  @wasm.thm("bitzero_num"),
                  @wasm.thm("map_option"),
                  @lists.thm("MAP"),
                  @wasm.thm("those"),
                ]),
              ]),
            ),
            solve(
              seq([gen, @tactics.match_mp_tac(thm("tlsf_take_body")), arw([])]),
            ),
            solve(
              seq([
                gen,
                rw([thm("tlsf_take_pre"), thm("tlsf_take_post")]),
                @tactics.repeat_tac(@tactics.strip_tac),
                subst_vars(),
                rw([@lists.thm("LENGTH")]),
              ]),
            ),
          ]),
        ),
      ])
    },
  )
  let cp = call_pre(p, "(vs0 : List[Value])", "(lc0 : List[Value])")
  let cq = call_post(q, "(vs0 : List[Value])", "(lc0 : List[Value])")
  let _ = lemma(
    "tlsf_take_all",
    "\{env}, ∀ take_idx : Num, \{pv}, ∀ vs0 : List[Value], ∀ lc0 : List[Value], \{natives} → sl_triple_m(fs,tabs,inst,\{cp},[Call(take_idx)],\{cq},NIL)",
    () => {
      seq([
        gen,
        strip,
        @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
        @tactics.exists_tac(tm(spec)),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            seq([@tactics.match_mp_tac(specs), arw([])]),
            seq([
              @tactics.match_mp_tac(thm("sl_call_g")),
              rw([@class.thm("ETA_AX")]),
              @tactics.match_accept_tac(
                @simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(spec_call),
              ),
            ]),
          ]),
        ),
      ])
    },
  )
}

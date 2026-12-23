///|
fn tick_local_rule() -> Unit raise {
  let a = @logic.sassn
  let env = "∀ G : " +
    @logic.specs_ty +
    ", " +
    mod_vars +
    "∀ rp : " +
    a +
    ", ∀ p : " +
    a +
    ", ∀ ops : List[B_e], ∀ q : " +
    a +
    ", ∀ ls : List[" +
    a +
    "], ∀ b : Num, "
  let vars = "∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : " +
    heap +
    ", "
  let triple = (p : String) => {
    "sl_total_g(G,fs,tabs,inst,rp," + p + ",ops,q,ls,b)"
  }
  let body = "(vs,lc,gs,ms,h)"
  let each = "(" +
    vars +
    "p" +
    body +
    " → (∃ w : " +
    a +
    ", w" +
    body +
    " && " +
    triple("w") +
    "))"
  let all = ["sl_triple_g", "sl_term", "keep", "lift", "star"].map(thm)
  let each_part = (safe : Bool) => {
    @tactics.disch_then(cases => {
      seq([
        rw(all),
        strip,
        @tactics.first_assum(h => {
          let step = @drule.match_mp(cases)(h)
          @tactics.x_choose_then(tm("(w : " + a + ")"))(sub => {
            let t = @bool.conjunct2(sub)
            let proof = @simp.rewrite_rule(ths(all))(
              if safe {
                @bool.conjunct1(t)
              } else {
                @bool.conjunct2(t)
              },
            )
            seq([
              @tactics.assume_tac(@bool.conjunct1(sub)),
              @tactics.match_mp_tac(proof),
              if safe {
                @tactics.all_tac
              } else {
                se_witness(["(fr : " + @logic.hprop + ")"])
              },
              arw([]),
              se_witness(["(j : Num)"]),
              arw([]),
              se_witness(["(h1 : " + heap + ")", "(h2 : " + heap + ")"]),
              arw([]),
              @logic.show_goal("raw"),
            ])
          })(step)
        }),
      ])
    })
  }
  let _ = lemma(
    "se_total_local",
    env + each + " → " + triple("p"),
    seq([
      gen,
      rw([thm("sl_total_g")]),
      @tactics.thenl(
        seq([
          @tactics.disch_tac,
          @tactics.conj_tac,
          @tactics.first_x_assum(t => @tactics.mp_tac(t)),
        ]),
        @list.List([each_part(true), each_part(false)]),
      ),
    ]),
  )
}

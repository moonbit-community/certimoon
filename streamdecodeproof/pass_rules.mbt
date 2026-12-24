// A pass can return, leave for the input-starved suffix, or jump to a
// smaller rank. Retain all three continuations while hiding the local
// word and heap witnesses of an individual native path.

///|
fn sd_pass_rules() -> Unit raise {
  let sa = @logic.sassn
  let env = "∀ G : \{@logic.specs_ty}, " + mod_vars + "∀ rp : \{sa}, "
  let args = "∀ es : List[B_e], ∀ q : \{sa}, ∀ ls : List[\{sa}], ∀ b : Num, "
  let total = (pre : String) => "sl_total_g(G,fs,tabs,inst,rp,\{pre},es,q,ls,b)"
  let pp = "(A,List[Value],List[Value],List[Value],Num,\{heap}) -> Bool"
  let exists = "\{state_lambda} ∃ x : A, pp(x,vs,lc,gs,ms,h)"
  let either = "\{state_lambda} p(vs,lc,gs,ms,h) || u(vs,lc,gs,ms,h)"
  let _ = lemma(
    "sd_total_hide",
    env +
    "∀ pp : \{pp}, " +
    args +
    "(∀ x : A, \{total("pp(x)")}) → \{total(exists)}",
    seq([
      rw([thm("sl_total_g")]),
      gen,
      @tactics.disch_tac,
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.match_mp_tac(thm("sl_ex_g")),
            @meson.asm_meson_tac(ths([])),
          ]),
          seq([
            @tactics.pop_assum(t => @tactics.mp_tac(t)),
            rw([thm("sl_term"), thm("keep"), thm("lift_ex")]),
            @meson.meson_tac(ths([])),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_total_choice",
    env +
    "∀ p : \{sa}, ∀ u : \{sa}, " +
    args +
    "\{total("p")} && \{total("u")} → \{total(either)}",
    seq([
      rw([thm("sl_total_g")]),
      gen,
      @tactics.disch_tac,
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.match_mp_tac(thm("sl_or_g")),
            @meson.asm_meson_tac(ths([])),
          ]),
          seq([
            @tactics.pop_assum(t => @tactics.mp_tac(t)),
            rw([
              thm("sl_term"),
              thm("keep"),
              thm("lift"),
              thm("star_or"),
              @class.thm("ETA_AX"),
            ]),
            @meson.meson_tac(ths([])),
          ]),
        ]),
      ),
    ]),
  )
  def(
    "sd_entails",
    "sd_entails((p : \{sa}),(q : \{sa})) == (\{state_all}p(vs,lc,gs,ms,h) → q(vs,lc,gs,ms,h))",
  )
  let inc = "sd_entails(rp,ret) && sd_entails(q,post)"
  for loop_ in [false, true] {
    let ctrl = if loop_ { "∀ old : \{sa}, ∀ jump : \{sa}, " } else { "" }
    let cond = if loop_ { inc + " && sd_entails(old,jump)" } else { inc }
    let pre = "\{state_lambda}(\{cond}) && p(vs,lc,gs,ms,h)"
    let labels = if loop_ { "CONS(old,ls)" } else { "ls" }
    let new_ls = if loop_ { "CONS(jump,ls)" } else { "ls" }
    let label = if loop_ {
      seq([
        @tactics.gen_tac,
        @tactics.struct_cases_tac(
          @bool.spec(tm("(i : Num)"), @nums.thm("num_CASES")),
        ),
        rw([@lists.thm("EL"), @lists.thm("HD"), @lists.thm("TL")]),
        strip,
        @tactics.first_assum(t => @tactics.match_mp_tac(t)),
        arw([]),
      ])
    } else {
      seq([strip, arw([])])
    }
    let _ = lemma(
      if loop_ {
        "sd_total_pass"
      } else {
        "sd_total_path"
      },
      env +
      "∀ p : \{sa}, " +
      args +
      "∀ ret : \{sa}, ∀ post : \{sa}, " +
      ctrl +
      "sl_total_g(G,fs,tabs,inst,rp,p,es,q,\{labels},b) → sl_total_g(G,fs,tabs,inst,ret,\{pre},es,post,\{new_ls},b)",
      seq([
        rw([thm("sl_total_g")]),
        gen,
        @tactics.disch_tac,
        @logic.split_conjs(),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            seq([
              @tactics.match_mp_tac(thm("sl_pure_g")),
              rw([thm("sd_entails")]),
              @tactics.disch_tac,
              @logic.split_conjs(),
              @tactics.match_mp_tac(thm("sl_conseq_ret_g")),
              @tactics.exists_tac(tm("(rp : \{sa})")),
              arw([]),
              @tactics.match_mp_tac(thm("sl_conseq_g")),
              sd_witness([
                "(p : \{sa})",
                "(q : \{sa})",
                labels
                .replace_all(old="ls", new="(ls : List[\{sa}])")
                .replace_all(old="old", new="(old : \{sa})"),
              ]),
              arw([@lists.thm("LENGTH")]),
              label,
            ]),
            seq([@tactics.match_mp_tac(thm("sd_term_pure")), arw([])]),
          ]),
        ),
      ]),
    )
  }
}

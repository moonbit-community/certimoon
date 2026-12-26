// Relate the two mutable counters in locals 9 and 10 to the two slices
// and to the bytes carried across successive iterations. A fresh call
// may discharge a retry obligation by supplying a nonempty suffix.

///|
let se_progress_ok = "proper && (debt == 0 || 0 < n)"

///|
fn se_resume() -> Unit raise {
  let l = @lists.thm
  let fresh = "se_live(fmt,mode,preset,state,seen,sent,phase," +
    se_progress_ok +
    ",n,flushes)"
  let goal = stream_detail +
    "∀ n : Num, " +
    stream_live +
    " && (phase == 1 || n == 0) → " +
    fresh +
    " && (∃ k : Num, k <= 32768 && " +
    abi_word("state", 60, "k") +
    ")"
  let vars = stream_parts.map(v => "(" + v + ")")
  let ph = "(phase : Num)"
  let n = "(n : Num)"
  let args = se_cfg +
    [ph, buf_seen] +
    vars[:5].to_owned() +
    [vars[8], vars[9], vars[11], vars[12]]
  let _ = lemma(
    "se_resume",
    goal,
    seq([
      gen,
      rw([thm("se_live")]),
      @tactics.disch_then(h => {
        let (prior, ready) = @bool.conj_pair(h)
        let hs = se_fields(prior)
        se_open(vars, pack => {
          let facts = se_fields(pack)
          let suffix = @kernel.rand(@equal.rhs(@kernel.concl(facts[0])))
          let words = @simp.pure_rewrite_rule(ths([@equal.sym(facts[0])]))(
            @bool.ispecl(
              @list.List(args.map(tm) + [suffix]),
              thm("se_control_read"),
            ),
          )
          let raw = @drule.match_mp(
            arith("∀ k : Num, ∀ f : Num, k+f == 32768 → k <= 32768"),
          )(facts[2])
          let size = seq([
            se_witness(["LENGTH(" + vars[9] + ")"]),
            @tactics.accept_tac(@bool.conj(raw, se_fields(words)[10])),
          ])
          let other = @tactics.disch_then(t => {
            let empty = @bool.conjunct1(@bool.mp(facts[7], t))
            seq([
              rw([empty]),
              @tactics.mp_tac(ready),
              @tactics.mp_tac(t),
              @int.arith_tac,
            ])
          })
          let flush_other = @tactics.disch_then(t => {
            let keep = @bool.mp(facts[8], t)
            seq([
              rw([
                @bool.conjunct1(keep),
                @bool.conjunct1(@bool.conjunct2(keep)),
              ]),
              @tactics.mp_tac(ready),
              @tactics.mp_tac(t),
              @int.arith_tac,
            ])
          })
          let model = @tactics.disch_then(t => {
            let (ok, more) = @bool.conj_pair(t)
            let old = @bool.mp(facts[11], ok)
            let update = at(
              "se_buffered_fill",
              se_cfg +
              [
                buf_seen,
                buf_sent,
                vars[12],
                "(flushes : Num)",
                vars[8],
                vars[9],
                vars[3],
                vars[4],
                "(debt : Num)",
                "(NIL : " + bs + ")",
                n,
              ],
            )
            @tactics.thenl(
              seq([@tactics.mp_tac(old), @class.cond_cases_tac, rw([])]),
              @list.List([
                @tactics.disch_then(before => {
                  let now = se_accept(update, [before, more])
                  @tactics.accept_tac(
                    @simp.rewrite_rule(
                      ths([l("APPEND_NIL"), l("LENGTH"), @arith.thm("SUB_0")]),
                    )(now),
                  )
                }),
              ]),
            )
          })
          let rebuild = seq([
            se_witness(vars),
            @tactics.thenl(
              @tactics.repeat_tac(@tactics.conj_tac),
              @list.List(
                facts[:7].to_owned().map(@tactics.accept_tac) +
                [
                  other,
                  flush_other,
                  @tactics.accept_tac(facts[9]),
                  @tactics.accept_tac(facts[10]),
                  model,
                ],
              ),
            ),
          ])
          @tactics.thenl(
            @tactics.repeat_tac(@tactics.conj_tac),
            @list.List(
              hs[:4].to_owned().map(@tactics.accept_tac) + [rebuild, size],
            ),
          )
        })(hs[4])
      }),
    ]),
    kind="theorem",
  )
}

///|
let se_spills : Array[Int32] = [14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25]

///|
fn se_cursor_args() -> Array[String] {
  se_cfg +
  stream_params.map(v => "(" + v + ")") +
  se_env[2:6].to_owned() +
  [se_env[7]] +
  se_step_args
}

///|
fn se_cursor() -> String {
  "se_cursor(" + se_cursor_args().join(",") + ")"
}

///|
fn se_begin_cursor() -> Unit raise {
  let args = se_cursor_args()
  let locals = gate_registers()
  let tmp = se_spills.map(i => "tmp_" + i.to_string())
  for i, k in se_spills {
    locals[k] = tmp[i]
  }
  locals[9] = "word(taken)"
  locals[10] = "word(ph)"
  locals[11] = "word(LENGTH(emitted))"
  let edited = "APPEND(take(pos,buf),APPEND(emitted,drop(pos+LENGTH(emitted),buf)))"
  let accepted = "APPEND(seen,take(taken,drop(off,input)))"
  let fl = "(if phase == 1 && action == 2 && ph == 4 { flushes+1 } else { flushes })"
  let current = "se_live(fmt,mode,preset,now," +
    accepted +
    ",APPEND(sent,emitted),ph," +
    se_progress_ok +
    ",n-taken," +
    fl +
    ")"
  let ctx = "se_step_memory(" +
    se_rc_env +
    abi_regions("now", edited) +
    ",gs,ms,h)"
  let defs = "∃ now : " +
    bs +
    ", ∃ taken : Num, ∃ emitted : " +
    bs +
    ", ∃ ph : Num, ∃ k : Num, " +
    tmp.map(v => "∃ " + v + " : Word[32], ").join("")
  let c = "se_cursor(" +
    args.join(",") +
    ",(rank : Num),(vs : List[Value]),(lc : List[Value]),(gs : List[Value]),(ms : Num),(h : " +
    heap +
    "))"
  def(
    "se_cursor",
    c +
    " == (" +
    defs +
    "vs == NIL && lc == " +
    values(locals) +
    " && taken <= n && LENGTH(emitted) <= cap && " +
    "LENGTH(now) == LENGTH(state) && (ph == 1 || (taken == n && (if ph == 4 { action == 2 } else { action == 1 }))) && ((phase == 3 || phase == 4) → (phase == 3 → ph == 3 && emitted == NIL) && (phase == 4 → ph == 4)) && " +
    "k <= 32768 && " +
    abi_word("now", 60, "k") +
    " && rank == se_rank(n-taken,k,ph == 1) && " +
    current +
    " && " +
    ctx +
    ")",
  )
  let into = "∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : " +
    heap +
    ", " +
    gate_exit() +
    "(vs,lc,gs,ms,h) → se_step_start(" +
    se_cursor() +
    ",n,vs,lc,gs,ms,h)"
  let pre = stream_detail +
    stream_live +
    " → (" +
    se_accepted +
    "(" +
    into +
    "))"
  let k = "(k : Num)"
  let ph = "(phase : Num)"
  let lc = @lists.thm
  let _ = lemma(
    "se_begin_cursor",
    pre,
    seq([
      gen,
      @tactics.disch_then(live => {
        seq([
          gen,
          @tactics.disch_then(req => {
            let allowed = se_fields(req)[1]
            let lift = @drule.match_mp(
              @class.taut(
                tm(
                  "∀ x : Bool, ∀ y : Bool, ∀ z : Bool, x || (y && z) → x || y",
                ),
              ),
            )(allowed)
            let resumed = se_accept(
              at(
                "se_resume",
                se_cfg + stream_params.map(v => "(" + v + ")") + ["(n : Num)"],
              ),
              [live, lift],
            )
            let (state, size) = @bool.conj_pair(resumed)
            @tactics.x_choose_then(tm(k))(read => {
              seq([
                rw([thm("st"), thm("se_step_start")]),
                strip,
                arw([]),
                se_witness([k, ph + " == 1"]),
                rw([@bool.conjunct1(read), thm("se_cursor")]),
                se_witness(
                  ["(state : " + bs + ")", "0", "(NIL : " + bs + ")", ph, k] +
                  Array::make(11, word(z)),
                ),
                arw([
                  lc("LENGTH"),
                  lc("APPEND"),
                  lc("APPEND_NIL"),
                  thm("bulk_join"),
                  @wasm.thm("take"),
                  thm("crc_empty_slice"),
                  @arith.thm("ADD_CLAUSES"),
                  @arith.thm("SUB_0"),
                  @arith.thm("LE_0"),
                  arith("∀ ph : Num, ∀ a : Num, !(ph == 1 && a == 2 && ph == 4)"),
                  state,
                  read,
                ]),
                @tactics.mp_tac(allowed),
                @class.cond_cases_tac,
                @int.arith_tac,
              ])
            })(size)
          }),
        ])
      }),
    ]),
    kind="theorem",
  )
}

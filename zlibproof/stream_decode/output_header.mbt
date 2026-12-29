// The history length saturates while the write index wraps. Before
// saturation they must still agree for the next validator invocation.

///|
fn sd_history_bounds() -> Unit raise {
  let p = "(p : Num)"
  let k = "(k : Num)"
  let h = "(h : Num)"
  let _ = lemma(
    "sd_history_bounds",
    "∀ h : Num, ∀ p : Num, ∀ k : Num, p < 32768 && (h < 32768 → p == h) → " +
    "ring_len(h+k) <= 32768 && MOD(p+k,32768) < 32768 && (ring_len(h+k) < 32768 → MOD(p+k,32768) == ring_len(h+k))",
    seq([
      gen,
      @tactics.disch_tac,
      rw([thm("ring_len"), @arith.thm("MOD_LT_EQ")]),
      @class.cond_cases_tac,
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @logic.have("\{p}+\{k} < 32768 && \{p} == \{h}", @int.asm_arith_tac),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_final_header() -> Unit raise {
  let xs = sd_xs
  let code = word("rc")
  let (_, writes) = sd_header_stores(
    xs,
    [(32, code)],
    Array::makei(30, i => 4 * i),
  )
  let _ = lemma(
    "sd_final_header",
    "∀ xs : \{bs}, ∀ rc : Word[32], 40960 <= LENGTH(xs) && sd_common(xs) && sd_private(xs) && " +
    "((sd_at(xs,12) == 10 && val(rc) == 0) || (sd_at(xs,12) == 11 && val(rc) == 4294967295)) → sd_valid(sd_write(xs,32,rc))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      writes,
      rw([thm("sd_valid")]),
      @tactics.undisch_tac(tm("sd_common(\{xs})")),
      @tactics.undisch_tac(tm("sd_private(\{xs})")),
      arw([thm("sd_common"), thm("sd_private")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
      g => @tactics.accept_tac(@class.taut(g.1))(g),
    ]),
  )
}

///|
fn sd_preserved_header(
  view : String,
  next : String,
  offsets : Array[Int32],
) -> String {
  Array::makei(30, i => 4 * i)
  .filter(i => !offsets.contains(i))
  .map(i => "sd_at(\{next},\{i}) == sd_at(\{view},\{i})")
  .join(" && ")
}

///|
fn sd_emit_header() -> Unit raise {
  let view = "(view : \{bs})"
  let next = "(next : \{bs})"
  let k = "(k : Num)"
  let old = (i : Int32) => "sd_at(\{view},\{i})"
  let fresh = (i : Int32) => "sd_at(\{next},\{i})"
  let keep = sd_preserved_header(view, next, [0, 4, 12, 40, 56, 60, 80, 108])
  let facts = "sd_running(\{view}) && \{keep} && \{fresh(56)} == ring_len(\{old(56)}+\{k}) && \{fresh(60)} == MOD(\{old(60)}+k,32768) && " +
    "\{fresh(80)} <= \{old(80)} && \{fresh(108)} == 0 && 2 <= \{fresh(12)} && \{fresh(12)} <= 10"
  let stmt = tm(
    "∀ view : \{bs}, ∀ next : \{bs}, ∀ k : Num, \{facts} → sd_common(next) && sd_private(next)",
  )
  let (vs, imp) = @basics.strip_forall(stmt)
  let (pre, goal) = @basics.dest_imp(imp)
  let given = sd_fields(@kernel.assume_rule(pre))
  let run = sd_unfold("sd_running", given[0])
  let bounds = sd_fields(
    sd_apply(
      at("sd_history_bounds", [old(56), old(60), k]),
      sd_unfold("sd_common", run[2]),
    ),
  )
  let rest = given[1:].to_owned() +
    sd_unfold("sd_common", run[2]) +
    sd_unfold("sd_private", run[3]) +
    bounds
  let eq = @simp.pure_rewrite_conv(ths([thm("sd_common"), thm("sd_private")]))(
    goal,
  )
  let prf = sd_fill(@equal.rhs(@kernel.concl(eq)), rest, g => {
    sd_under(g, rest, seq([arw([]), @int.asm_arith_tac]))
  })
  sd_closed(
    "sd_emit_header",
    stmt,
    @bool.genl(vs, @bool.disch(pre, @kernel.eq_mp(@equal.sym(eq), prf))),
  )
}

///|
fn sd_output_running() -> Unit raise {
  let s = sd_state
  let _ = lemma(
    "sd_output_running",
    "∀ state : \{bs}, sd_common(state) && sd_private(state) && sd_at(state,108) == 0 && sd_at(state,68) == 0 && " +
    "(sd_at(state,12) == 8 || sd_at(state,12) == 2 || (sd_at(state,12) == 4 && 0 < sd_at(state,80) && sd_at(state,52) == 0) || " +
    "(sd_at(state,12) == 9 && 0 < sd_at(state,80) && sd_at(state,80) <= 258 && 0 < sd_at(state,84) && sd_at(state,84) <= sd_at(state,56) && sd_at(state,84) <= sd_at(state,44))) → sd_running(\{s})",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([thm("sd_running")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      arw([]),
    ]),
  )
}

///|
fn sd_output_bounds() -> Unit raise {
  let _ = lemma(
    "sd_output_bounds",
    "∀ state : \{bs}, sd_running(state) && sd_at(state,68) == 0 && sd_at(state,76) == 0 → sd_at(state,64) == 0 && sd_at(state,72) == 0 && sd_at(state,60) < 32768 && " +
    "sd_at(state,56) <= 32768 && (sd_at(state,56) < 32768 → sd_at(state,60) == sd_at(state,56)) && " +
    "(sd_at(state,12) == 4 → 0 < sd_at(state,80) && sd_at(state,80) <= 65535 && sd_at(state,52) == 0 && sd_at(state,48) == 0) && " +
    "(sd_at(state,12) == 9 → 0 < sd_at(state,80) && sd_at(state,80) <= 258 && 1 <= sd_at(state,84) && sd_at(state,84) <= sd_at(state,56) && sd_at(state,84) <= sd_at(state,44))",
    seq([
      gen,
      @tactics.disch_then(h => {
        let hs = sd_fields(h)
        let run = sd_unfold("sd_running", hs[0])
        let common = sd_unfold("sd_common", run[2])
        let hidden = sd_unfold("sd_private", run[3])
        let sub = @simp.rewrite_rule(ths([hs[1], hs[2], @arith.thm("EXP")]))
        let clean = [
          sub(hidden[1]),
          sub(hidden[3]),
          common[13],
          common[12],
          common[14],
          hidden[12],
        ]
        let mode = (ph : String) => {
          @tactics.disch_then(t => {
            let cond = @simp.rewrite_rule(ths([]))(
              @equal.conv_rule(
                @calc_num.num_reduce_conv,
                @simp.rewrite_rule(ths([t]))(run[4]),
              ),
            )
            let bounds = if ph == "4" {
              sd_fields(cond) +
              [sub(@simp.rewrite_rule(ths(sd_fields(cond)))(common[11]))]
            } else {
              sd_fields(cond)
            }
            seq([
              seq(bounds.map(u => @tactics.assume_tac(u))),
              @int.asm_arith_tac,
            ])
          })
        }
        seq([
          seq(clean.map(u => @tactics.assume_tac(u))),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(
            @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
          ),
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          g => {
            if @basics.aconv(
                @basics.dest_imp(g.1).0,
                tm("sd_at(\{sd_state},12) == 4"),
              ) {
              mode("4")(g)
            } else {
              mode("9")(g)
            }
          },
        ])
      }),
    ]),
  )
}

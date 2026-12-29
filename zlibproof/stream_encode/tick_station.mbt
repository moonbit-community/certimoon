// A point inside the body has the same rank until the block is emitted.
// Draining changes only the output counter. Filling moves bytes from
// the input counter's remainder into the buffered block.

///|
let ti_rank = "(rank : Num)"

///|
let ti_take = "(taken : Num)"

///|
let ti_out : String = "(emitted : " + bs + ")"

///|
let ti_phase = "(ph : Num)"

///|
let ti_now : String = "(now : " + bs + ")"

///|
let ti_k = "(k : Num)"

///|
let ti_nil : String = "(NIL : " + bs + ")"

///|
let ti_spills : Array[String] = se_spills.map(i => word("tmp_" + i.to_string()))

///|
let ti_temps : Array[String] = [ti_take, ti_out, ti_phase] + ti_spills

///|
let ti_vars : Array[String] = ti_temps + tv_parts

///|
let ti_state : Array[String] = ["(vs : List[Value])", "(lc : List[Value])"] +
  tv_heap

///|
let ti_init : String = "LENGTH((state : " + bs + "))"

///|
let ti_bound = "val((p : Word[32]))+98656 <= 4294967296"

///|
priv struct Turn {
  took : String
  sent : String
  ph : String
  fields : Array[String]
  tmp : Array[String]
}

///|
fn ti_first() -> Turn {
  {
    took: ti_take,
    sent: ti_out,
    ph: ti_phase,
    fields: tv_parts.copy(),
    tmp: ti_spills.copy(),
  }
}

///|
fn Turn::tuple(t : Turn) -> Array[String] {
  [t.took, t.sent, t.ph] + t.tmp + t.fields
}

///|
fn Turn::registers(t : Turn) -> Array[String] {
  let lc = gate_registers()
  lc[20] = "word(" + ti_init + ")"
  for i, k in se_spills {
    lc[k] = t.tmp[i]
  }
  lc[9] = "word(" + t.took + ")"
  lc[10] = "word(" + t.ph + ")"
  lc[11] = "word(LENGTH(" + t.sent + "))"
  lc
}

///|
fn Turn::accepted(t : Turn) -> String {
  "APPEND(" +
  buf_seen +
  ",take(" +
  t.took +
  ",drop((off : Num)," +
  input_arg +
  ")))"
}

///|
fn Turn::delivered(t : Turn) -> String {
  "APPEND(" + buf_sent + "," + t.sent + ")"
}

///|
fn Turn::dest(t : Turn) -> String {
  "APPEND(take((pos : Num)," +
  emit_buf +
  "),APPEND(" +
  t.sent +
  ",drop(pos+LENGTH(" +
  t.sent +
  "),buf)))"
}

///|
fn Turn::context(t : Turn) -> Array[String] {
  let args = tv_env.copy()
  args[9] = t.dest()
  args
}

///|
fn Turn::page_args_fl(t : Turn, fl : String) -> Array[String] {
  se_cfg +
  [
    t.accepted(),
    t.delivered(),
    t.ph,
    "((proper : Bool) && ((debt : Num) == 0 || 0 < (n : Num)))",
    "((n : Num)-" + t.took + ")",
    fl,
    ti_init,
  ] +
  t.fields
}

///|
fn Turn::page_args(t : Turn) -> Array[String] {
  let fl = "(if (phase : Num) == 1 && (action : Num) == 2 && " +
    t.ph +
    " == 4 { (flushes : Num)+1 } else { (flushes : Num) })"
  t.page_args_fl(fl)
}

///|
fn Turn::page(t : Turn) -> String {
  "se_page(" + t.page_args().join(",") + ")"
}

///|
fn Turn::page_fl(t : Turn, fl : String) -> String {
  "se_page(" + t.page_args_fl(fl).join(",") + ")"
}

///|
fn Turn::contents(t : Turn) -> String {
  "se_contents(" +
  (t.context() + se_cfg + [t.accepted(), t.ph, ti_init] + t.fields).join(",") +
  ")"
}

///|
fn Turn::stack(t : Turn, top : Array[String]) -> String {
  "st(" + values(top) + "," + values(t.registers()) + "," + t.contents() + ")"
}

///|
fn Turn::limits(t : Turn) -> String {
  let x = t.took
  let y = t.sent
  let ph = t.ph
  let k = "LENGTH(" + t.fields[9] + ")"
  x +
  " <= (n : Num) && LENGTH(" +
  y +
  ") <= (cap : Num) && (" +
  ph +
  " == 1 || (" +
  x +
  " == n && (if " +
  ph +
  " == 4 { (action : Num) == 2 } else { (action : Num) == 1 }))) && (((phase : Num) == 3 || phase == 4) → (phase == 3 → " +
  ph +
  " == 3 && " +
  y +
  " == NIL) && (phase == 4 → " +
  ph +
  " == 4)) && " +
  ti_rank +
  " == se_rank(n-" +
  x +
  "," +
  k +
  "," +
  ph +
  " == 1) && " +
  t.page()
}

///|
fn ti_stage(k : Int32) -> String {
  "se_stage_" +
  k.to_string() +
  "(" +
  se_cursor_args().join(",") +
  "," +
  ti_rank +
  ")"
}

///|
fn ti_condition(k : Int32) -> String {
  let extra = [
    "(waiting : " + bs + ") == NIL",
    "!(" + ti_phase + " == 4)",
    ti_phase + " == 1",
    ti_take + " == (n : Num)",
    "!((action : Num) == 0)",
    "(action : Num) == 1",
  ]
  if k == 0 {
    "true"
  } else {
    extra[:k].to_owned().join(" && ")
  }
}

///|
fn ti_stages() -> Unit raise {
  let t = ti_first()
  let inputs = se_cursor_args() + [ti_rank] + ti_state
  let args = ti_state.join(",")
  let pre = "(" + t.limits() + ") && (" + t.stack([]) + ")(" + args + ")"
  for k in 0..<7 {
    def(
      "se_stage_" + k.to_string(),
      ti_stage(k) +
      "(" +
      args +
      ") == (" +
      tick_bind(ti_vars, q="∃ ") +
      "(" +
      ti_condition(k) +
      ") && " +
      pre +
      ")",
    )
  }
  let vars = tick_bind(inputs)
  let start = se_cursor() + "(" + ti_rank + "," + args + ")"
  let first = ti_stage(0) + "(" + args + ")"
  let one = [ti_now, ti_take, ti_out, ti_phase, ti_k] + ti_spills
  let need = se_cfg +
    [ti_now] +
    t.page_args()[3:9].to_owned() +
    t.context() +
    tv_heap +
    [ti_k]
  let _ = lemma(
    "se_stage_enter",
    vars + ti_bound + " && " + start + " → " + first,
    seq([
      gen,
      @simp.pure_rewrite_tac(ths([thm("se_cursor")])),
      @tactics.disch_then(h => {
        let (space, point) = @bool.conj_pair(h)
        se_open(one, data => {
          let f = se_fields(data)
          let pack = se_accept(at("se_state_open", need), [
            space,
            f[7],
            f[8],
            f[10],
            f[11],
          ])
          se_open(tv_parts, layout => {
            let a = se_fields(layout)
            let cv = @simp.pure_rewrite_rule(ths([a[1], f[4]]))
            let guard_ = se_pack([f[2], f[3], f[5], f[6], cv(f[9]), cv(a[0])])
            let memory = se_pack([f[0], f[1], cv(a[2])])
            seq([
              @simp.pure_rewrite_tac(ths([thm("se_stage_0")])),
              se_witness(ti_vars),
              @simp.pure_rewrite_tac(ths([thm("st")])),
              @tactics.accept_tac(
                se_pack([@tactics.prove(tm("true"), rw([])), guard_, memory]),
              ),
            ])
          })(pack)
        })(point)
      }),
    ]),
    kind="theorem",
  )
}

///|
fn ti_cursor_return() -> Unit raise {
  let t = ti_first()
  let full = se_cursor_args() + [ti_rank] + ti_state
  let args = ti_state.join(",")
  let target = se_cursor() + "(" + ti_rank + "," + args + ")"
  let get = at("se_state_close", t.page_args() + t.context() + tv_heap)
  let raw = "LENGTH(" + tv_parts[9] + ")"
  let _ = lemma(
    "se_stage_leave",
    tick_bind(full) +
    ti_bound +
    " && " +
    ti_stage(0) +
    "(" +
    args +
    ") → " +
    target,
    seq([
      gen,
      rw([thm("se_stage_0"), thm("st")]),
      @tactics.disch_then(h => {
        let (bound, vars) = @bool.conj_pair(h)
        se_open(ti_vars, body => {
          let f = se_fields(body)
          let close = se_accept(get, [bound, f[5], f[8]])
          let size = se_fields(
              @simp.pure_rewrite_rule(ths([thm("se_page")]))(f[5]),
            )[6]
          let lim = @drule.match_mp(
            arith("∀ a : Num, ∀ b : Num, a+b == 32768 → a <= 32768"),
          )(size)
          se_open([ti_now], out => {
            let g = se_fields(out)
            let old = se_pack([
              f[6],
              f[7],
              f[0],
              f[1],
              g[0],
              f[2],
              f[3],
              lim,
              g[5],
              f[4],
              g[1],
              g[8],
            ])
            seq([
              @simp.pure_rewrite_tac(ths([thm("se_cursor")])),
              se_witness([ti_now, ti_take, ti_out, ti_phase, raw] + ti_spills),
              @tactics.accept_tac(old),
            ])
          })(close)
        })(vars)
      }),
    ]),
    kind="theorem",
  )
}

///|
fn ti_reply() -> String {
  "se_reply(" + se_cursor_args().join(",") + ")"
}

///|
fn ti_goal() -> String {
  let after = abi_step_post(
    abi_advance().replace_all(
      old="inv(updated,",
      new="se_live(fmt,mode,preset,updated,",
    ),
  )
  let result = "(rc : Word[32]) => (after : " + regions + ") => (" + after + ")"
  @logic.body_post("se_step_answer(" + se_rc_env + result + ")")
}

///|
fn ti_reply_rule() -> Unit raise {
  let t = ti_first()
  let status = "(status : Num)"
  t.fields[0] = ti_take
  t.fields[1] = "LENGTH(" + ti_out + ")"
  t.fields[2] = status
  let ctx = se_cursor_args()
  let args = ti_state.join(",")
  def(
    "se_reply",
    "se_reply(" +
    (ctx + ti_state).join(",") +
    ") == (" +
    ti_goal() +
    ")(" +
    args +
    ")",
  )
  let fl_reply = "(if (phase : Num) == 1 && (action : Num) == 2 && ((status : Num) == 4 || " +
    ti_phase +
    " == 4) { (flushes : Num)+1 } else { (flushes : Num) })"
  let end_ = "(status == 0 && ph == 3 && action == 1 && taken == n)"
  let need = "(status == 1 && ph == 1 && action == 0 && taken == n && waiting == NIL)"
  let flushed_ = "(status == 4 && ph == 1 && action == 2 && taken == n && waiting == NIL && raw == NIL)"
  let wait = "(status == 2 && LENGTH(emitted) == cap && 0 < LENGTH(waiting) && (ph == 1 || (ph == 2 && action == 1 && taken == n) || (ph == 4 && action == 2 && taken == n)))"
  let reply = "(" + end_ + " || " + need + " || " + flushed_ + " || " + wait + ")"
  let done = "((phase == 3 → status == 0 && taken == 0 && emitted == NIL) && (phase == 4 → status == 4 || (status == 2 && ph == 4)))"
  let claim = tick_bind(
      ctx +
      [ti_take, ti_out, ti_phase, status] +
      tv_parts[3:].to_owned() +
      ti_state[1:].to_owned(),
    ) +
    ti_bound +
    " && taken <= n && LENGTH(emitted) <= cap && " +
    reply +
    " && " +
    done +
    " && " +
    t.page_fl(fl_reply) +
    " && " +
    t.contents() +
    "(gs,ms,h) → " +
    ti_reply() +
    "(" +
    values(["word(status)"]) +
    ",lc,gs,ms,h)"
  let ret = at("se_state_close", t.page_args_fl(fl_reply) + t.context() + tv_heap)
  let dst = abi_regions(ti_now, t.dest())
    .replace_all(old="word_sub(src,", new="word_sub(" + word("src") + ",")
    .replace_all(old="word_sub(dst,", new="word_sub(" + word("dst") + ",")
    .replace_all(old="word_sub(table,", new="word_sub(" + word("table") + ",")
    .replace_all(old="word_sub(p,", new="word_sub(" + word("p") + ",")
    .replace_all(old="LENGTH(input)", new="LENGTH(" + input_arg + ")")
    .replace_all(old="LENGTH(tab)", new="LENGTH(" + se_step_args[5] + ")")
  let raw = "LENGTH(" + tv_parts[9] + ")"
  let start = "LENGTH(" + tv_parts[11] + ")"
  let n = "LENGTH(" + tv_parts[12] + ")"
  let project = [
      "se_result", "se_status", "se_phase", "se_pos", "se_pending", "se_left", "se_room",
    ].map(thm) +
    [@pair.thm("FST"), @pair.thm("SND")]
  let _ = lemma(
    "se_reply_ready",
    claim,
    seq([
      gen,
      @tactics.disch_then(h => {
        let f = se_fields(h)
        let attrs = se_fields(
          @simp.pure_rewrite_rule(ths([thm("se_page")]))(f[6]),
        )
        let close = se_accept(ret, [f[0], f[6], f[7]])
        se_open([ti_now], body => {
          let g = se_fields(body)
          let mem = @simp.pure_rewrite_rule(ths([thm("se_step_memory")]))(g[8])
          let total = seq([
            @tactics.strip_assume_tac(f[3]),
            @tactics.mp_tac(attrs[6]),
            @tactics.mp_tac(attrs[7]),
            @tactics.mp_tac(attrs[11]),
            @tactics.mp_tac(attrs[12]),
            @tactics.mp_tac(attrs[13]),
            @tactics.mp_tac(f[1]),
            @tactics.mp_tac(f[2]),
            arw(
              project +
              [@lists.thm("LENGTH"), @equal.gsym(@lists.thm("LENGTH_EQ_NIL"))],
            ),
            @int.asm_arith_tac,
          ])
          seq([
            @simp.pure_rewrite_tac(
              ths([thm("se_reply"), thm("se_step_answer")]),
            ),
            @logic.beta_goal(),
            @simp.pure_rewrite_tac(ths([mem])),
            rw([]),
            se_witness([word("word(" + status + ")"), dst]),
            rw([mem]),
            se_witness([ti_now, ti_take, ti_out, status]),
            rw(g + [f[1], f[2]]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                total,
                seq([
                  se_witness([ti_phase, raw, start, start + "+" + n]),
                  rw(g + [f[4], f[5]]),
                  total,
                ]),
              ]),
            ),
          ])
        })(close)
      }),
    ]),
    kind="theorem",
  )
}

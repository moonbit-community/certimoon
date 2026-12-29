// Relationships between delivered bytes, staged bytes, and the trace.
// debt records unconsumed input. It matters when a full block was slid
// just before a partial drain and the next block is still empty.

///|
let buf_vars : String = abi_types +
  "∀ seen : \{bs}, ∀ sent : \{bs}, ∀ waiting : \{bs}, ∀ flushes : Num, "

///|
let running_vars : String = buf_vars +
  "∀ hist : \{bs}, ∀ raw : \{bs}, ∀ c : Num, ∀ r : Num, ∀ debt : Num, "

///|
let flush_vars : String = buf_vars + "∀ hist : \{bs}, ∀ raw : \{bs}, "

///|
let buf_current = "se_buffered(fmt,mode,preset,seen,sent,waiting,hist,raw,c,r,debt,flushes)"

///|
let buf_ready = "se_buffered(fmt,mode,preset,seen,sent,NIL,hist,raw,c,r,debt,flushes)"

///|
let buf_flushing = "se_flushing(fmt,mode,preset,seen,sent,waiting,hist,raw,flushes)"

///|
let buf_sealed = "se_sealed(fmt,mode,preset,seen,sent,waiting,flushes)"

///|
let buf_lead = "(lead : \{bs})"

///|
let buf_wire = "(wire : \{bs})"

///|
let buf_seen = "(seen : \{bs})"

///|
let buf_sent = "(sent : \{bs})"

///|
fn buffered_rules() -> Unit raise {
  let l = @lists.thm
  let mode = se_cfg[1]
  let fmt = se_cfg[0]
  let d = se_cfg[2]
  let seed = "stream_seed(\{fmt},\{d})"
  let ctx = ["(hist : \{bs})", "(raw : \{bs})", "(c : Num)", "(r : Num)"]
  let front = [mode, ctx[0], ctx[1], ctx[2], ctx[3]] +
    event_args[5:].to_owned() +
    [seed, buf_lead, buf_wire]
  let source = "stream_seed(fmt,preset)"
  let nil = "(NIL : \{bs})"
  let started = "se_buffered(fmt,mode,preset,NIL,NIL,se_header(fmt,preset),se_history(preset),NIL,0,0,0,0)"
  let old = "se_sync_prefix(mode,\{source},lead,wire,hist,c,r,flushes,raw,debt)"
  let size = "sync_deflate_bound(LENGTH(seen),flushes,stream_overhead(fmt,preset))"
  let completed = "stream_sync_payload(mode,\{source},seen,flushes,body) && APPEND(sent,waiting) == stream_frame(fmt,preset,seen,body)"
  def(
    "se_trailer",
    "se_trailer(\{fmt},\{buf_seen}) == (if fmt == 0 { NIL } else if fmt == 1 { store_be32(adler32(seen)) } else { store_gtail(seen) })",
  )
  def(
    "se_buffered",
    "se_buffered(" +
    (se_cfg + [buf_seen, buf_sent, "(waiting : \{bs})"] + ctx + ["(debt : Num)", "(flushes : Num)"]).join(
      ",",
    ) +
    ") == (∃ lead : \{bs}, ∃ wire : \{bs}, seen == APPEND(lead,raw) && APPEND(sent,waiting) == APPEND(se_header(fmt,preset),wire) && \{old})",
  )
  def(
    "se_flushing",
    "se_flushing(" +
    (se_cfg + [buf_seen, buf_sent, "(waiting : \{bs})", ctx[0], ctx[1], "(flushes : Num)"]).join(",") +
    ") == (∃ wire : \{bs}, APPEND(sent,waiting) == APPEND(se_header(fmt,preset),wire) && " +
    "se_sync_prefix(mode,\{source},seen,wire,se_slide_window(hist,raw),0,0,flushes,NIL,0))",
  )
  def(
    "se_sealed",
    "se_sealed(" +
    (se_cfg + [buf_seen, buf_sent, "(waiting : \{bs})", "(flushes : Num)"]).join(",") +
    ") == (∃ body : \{bs}, \{completed})",
  )
  let assoc = l("APPEND_ASSOC")
  let app = [l("APPEND"), l("APPEND_NIL")]
  let _ = lemma(
    "se_stream_parts",
    abi_types +
    "∀ seen : \{bs}, ∀ body : \{bs}, " +
    "stream_frame(fmt,preset,seen,body) == APPEND(se_header(fmt,preset),APPEND(body,se_trailer(fmt,seen)))",
    seq([
      gen,
      rw(
        ["stream_frame", "se_header", "fast_zlib", "fast_gzip", "se_trailer"].map(
          thm,
        ),
      ),
      @class.asm_cases_tac(tm(fmt + " == 0")),
      @class.asm_cases_tac(tm(fmt + " == 1")),
      arw([]),
      arw(app),
    ]),
  )
  let _ = lemma(
    "se_frame_allowance",
    "∀ fmt : Num, ∀ preset : Option[\{bs}], LENGTH(se_header(fmt,preset)) <= stream_overhead(fmt,preset)",
    seq([
      gen,
      @tactics.struct_cases_tac(@bool.ispec(tm(d), @ind_types.cases("option"))),
      rw(
        [
          "se_header", "store_zhead", "store_ghead", "stream_overhead", "store_be32",
        ].map(thm) +
        [@ind_types.distinctness("option")],
      ),
      @class.asm_cases_tac(tm(fmt + " == 0")),
      @class.asm_cases_tac(tm(fmt + " == 1")),
      arw([]),
      rw([l("LENGTH")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "se_buffered_init",
    abi_types + "(fmt == 2 → preset == NONE) → " + started,
    seq([
      gen,
      @tactics.disch_tac,
      rw([thm("se_buffered")]),
      se_witness([nil, nil]),
      rw(app),
      have(
        seed + " == fast_seed(" + d + ")",
        seq([
          rw([thm("stream_seed")]),
          @class.cond_cases_tac,
          rw([]),
          @tactics.first_assum(h => {
            @tactics.first_assum(t => rw([@bool.mp(h, t), thm("fast_seed")]))
          }),
        ]),
      ),
      @tactics.mp_tac(at("se_sync_prefix_init", [mode, seed])),
      arw([thm("se_history"), thm("enc_window"), l("LENGTH")]),
    ]),
    kind="theorem",
  )
  let back = [@equal.gsym(assoc), l("APPEND_NIL")]
  let _ = lemma(
    "se_buffered_fill",
    running_vars +
    "∀ added : \{bs}, ∀ n : Num, " +
    "\{buf_current} && (debt == 0 || 0 < n) → " +
    "se_buffered(fmt,mode,preset,APPEND(seen,added),sent,waiting,hist,APPEND(raw,added),c,r,n-LENGTH(added),flushes)",
    seq([
      rw([thm("se_buffered")]),
      gen,
      @tactics.disch_then(h => {
        let (before, valid) = @bool.conj_pair(h)
        se_open([buf_lead, buf_wire], data => {
          let parts = se_fields(data)
          let step = se_accept(
            at("se_sync_prefix_fill", [
              mode, seed, buf_lead, buf_wire, ctx[0], ctx[2], ctx[3],
              "(flushes : Num)", ctx[1], "(debt : Num)", "(added : \{bs})", "(n : Num)",
            ]),
            [parts[2], valid],
          )
          seq([
            se_witness([buf_lead, buf_wire]),
            rw([parts[0], parts[1], step] + back),
          ])
        })(before)
      }),
    ]),
    kind="theorem",
  )
  let results = "∀ piece : \{bs}, ∀ y : Num, ∀ s : Num, "
  let nonfinal = "se_event(mode,hist,raw,c,r,piece,y,s,false)"
  let final_ = "se_event(mode,hist,raw,c,r,piece,y,s,true)"
  let open_ = (k : (@kernel.Thm, Array[@kernel.Thm]) -> @tactics.Tactic raise) => {
    seq([
      gen,
      rw([thm("se_buffered")]),
      @tactics.disch_then(h => {
        se_open([buf_lead, buf_wire], p => k(p, se_fields(h)))(
          @bool.conjunct1(h),
        )
      }),
    ])
  }
  let _ = lemma(
    "se_buffered_slide",
    running_vars +
    results +
    "\{buf_ready} && 0 < debt && LENGTH(raw) == 32768 && \{nonfinal} → " +
    "se_buffered(fmt,mode,preset,seen,sent,piece,raw,NIL,y,s,debt,flushes)",
    open_((p, hs) => {
      let a = se_fields(p)
      let proof = se_accept(
        at("se_sync_prefix_slide", front + ["(flushes : Num)", "(debt : Num)"]),
        [a[2], hs[1], hs[2], hs[3]],
      )
      let sent = @simp.rewrite_rule(ths([l("APPEND_NIL")]))(a[1])
      seq([
        se_witness([
          "APPEND(" + buf_lead + "," + ctx[1] + ")",
          "APPEND(" + buf_wire + "," + event_args[5] + ")",
        ]),
        rw([proof, sent, a[0], assoc, l("APPEND_NIL")]),
      ])
    }),
    kind="theorem",
  )
  let _ = lemma(
    "se_buffered_sync_empty",
    running_vars +
    "\{buf_ready} && debt == 0 && raw == NIL && LENGTH(hist) <= 32768 → " +
    "se_flushing(fmt,mode,preset,seen,sent,sync_marker(c,r),hist,NIL,SUC(flushes))",
    open_((p, hs) => {
      let a = se_fields(p)
      let pre = @simp.pure_rewrite_rule(ths([hs[1], hs[2]]))(a[2])
      let proof = @bool.mp(
        at("se_sync_prefix_sync_empty", [
          mode, seed, buf_lead, buf_wire, ctx[0], ctx[2], ctx[3], "(flushes : Num)",
        ]),
        pre,
      )
      let sent = @simp.rewrite_rule(ths([l("APPEND_NIL")]))(a[1])
      let seen_eq = @simp.rewrite_rule(ths([hs[2], l("APPEND_NIL")]))(a[0])
      let slide_nil = @bool.mp(at("se_slide_window_nil", [ctx[0]]), hs[3])
      seq([
        rw([thm("se_flushing")]),
        se_witness(["APPEND(" + buf_wire + ",sync_marker(c,r))"]),
        rw([proof, sent, seen_eq, slide_nil, assoc]),
      ])
    }),
    kind="theorem",
  )
  let _ = lemma(
    "se_buffered_sync_block",
    running_vars +
    results +
    "\{buf_ready} && debt == 0 && 0 < LENGTH(raw) && LENGTH(raw) <= 32768 && \{nonfinal} → " +
    "se_flushing(fmt,mode,preset,seen,sent,APPEND(piece,sync_marker(y,s)),hist,raw,SUC(flushes))",
    open_((p, hs) => {
      let a = se_fields(p)
      let pre = @simp.pure_rewrite_rule(ths([hs[1]]))(a[2])
      let proof = se_accept(
        at("se_sync_prefix_sync_block", front + ["(flushes : Num)"]),
        [pre, hs[2], hs[3], hs[4]],
      )
      let sent = @simp.rewrite_rule(ths([l("APPEND_NIL")]))(a[1])
      seq([
        rw([thm("se_flushing")]),
        se_witness(["APPEND(" + buf_wire + ",APPEND(" + event_args[5] + ",sync_marker(y,s)))"]),
        rw([
          @simp.pure_rewrite_rule(ths([assoc]))(proof),
          sent,
          a[0],
          assoc,
        ]),
      ])
    }),
    kind="theorem",
  )
  let _ = lemma(
    "se_flushing_finish",
    flush_vars +
    "se_flushing(fmt,mode,preset,seen,sent,NIL,hist,raw,flushes) → " +
    "se_buffered(fmt,mode,preset,seen,sent,NIL,se_slide_window(hist,raw),NIL,0,0,0,flushes)",
    seq([
      gen,
      rw([thm("se_flushing"), thm("se_buffered")]),
      @tactics.disch_then(
        se_open([buf_wire], p => {
          let a = se_fields(p)
          seq([
            se_witness([buf_seen, buf_wire]),
            rw([a[0], a[1], l("APPEND_NIL")]),
          ])
        }),
      ),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "se_buffered_finish",
    running_vars +
    results +
    "\{buf_ready} && debt == 0 && LENGTH(raw) <= 32768 && \{final_} → " +
    "se_sealed(fmt,mode,preset,seen,sent,APPEND(piece,se_trailer(fmt,seen)),flushes)",
    open_((p, hs) => {
      let a = se_fields(p)
      let pre = @simp.pure_rewrite_rule(ths([hs[1]]))(a[2])
      let proof = se_accept(
        at("se_sync_prefix_finish", front + ["(flushes : Num)"]),
        [pre, hs[2], hs[3]],
      )
      let sent = @simp.rewrite_rule(ths([l("APPEND_NIL")]))(a[1])
      seq([
        rw([thm("se_sealed")]),
        se_witness(["APPEND(" + buf_wire + "," + event_args[5] + ")"]),
        rw([proof, sent, a[0], assoc, thm("se_stream_parts")]),
      ])
    }),
    kind="theorem",
  )
  let drain = "∀ part : \{bs}, ∀ rest : \{bs}, waiting == APPEND(part,rest) && "
  let next = (goal : String) => {
    goal.replace_all(old="sent,waiting", new="APPEND(sent,part),rest")
  }
  for
    (name, vars, rel) in [
      ("se_buffered", running_vars, buf_current),
      ("se_flushing", flush_vars, buf_flushing),
      ("se_sealed", buf_vars, buf_sealed),
    ] {
    let _ = lemma(
      name + "_drain",
      vars + drain + rel + " → " + next(rel),
      seq([
        gen,
        @tactics.disch_then(h => {
          let old = @simp.rewrite_rule(
            ths([thm(name), @bool.conjunct1(h), assoc]),
          )(@bool.conjunct2(h))
          rw([thm(name), assoc, old])
        }),
      ]),
      kind="theorem",
    )
  }
  let _ = lemma(
    "se_buffered_bound",
    running_vars + "\{buf_current} → LENGTH(sent)+LENGTH(waiting) <= \{size}",
    seq([
      gen,
      rw([thm("se_buffered")]),
      @tactics.disch_then(
        se_open([buf_lead, buf_wire], p => {
          let a = se_fields(p)
          let length = (t : @kernel.Thm) => {
            @equal.ap_term(tm("(LENGTH : (" + bs + ") -> Num)"), t)
          }
          seq([
            @tactics.mp_tac(length(a[0])),
            @tactics.mp_tac(length(a[1])),
            @tactics.mp_tac(at("se_frame_allowance", [fmt, d])),
            @tactics.mp_tac(
              at(
                "se_sync_prefix_length",
                [seed, buf_lead, buf_wire, mode] +
                [ctx[0], ctx[2], ctx[3], "(flushes : Num)", ctx[1], "(debt : Num)", "LENGTH(" + buf_seen + ")"],
              ),
            ),
            rw([a[2], l("LENGTH_APPEND"), thm("sync_deflate_bound"), thm("store_bound_extra")]),
            @int.arith_tac,
          ])
        }),
      ),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "se_flushing_bound",
    flush_vars + "\{buf_flushing} → LENGTH(sent)+LENGTH(waiting) <= \{size}",
    seq([
      gen,
      rw([thm("se_flushing")]),
      @tactics.disch_then(
        se_open([buf_wire], p => {
          let a = se_fields(p)
          let length = (t : @kernel.Thm) => {
            @equal.ap_term(tm("(LENGTH : (" + bs + ") -> Num)"), t)
          }
          seq([
            @tactics.mp_tac(length(a[0])),
            @tactics.mp_tac(at("se_frame_allowance", [fmt, d])),
            @tactics.mp_tac(
              at(
                "se_sync_prefix_length",
                [seed, buf_seen, buf_wire, mode, "se_slide_window(\{ctx[0]},\{ctx[1]})", "0", "0", "(flushes : Num)", nil, "0", "LENGTH(" + buf_seen + ")"],
              ),
            ),
            rw([a[1], l("LENGTH_APPEND"), thm("sync_deflate_bound"), thm("store_bound_extra")]),
            @int.arith_tac,
          ])
        }),
      ),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "se_sealed_bound",
    buf_vars + "\{buf_sealed} → LENGTH(sent)+LENGTH(waiting) <= \{size}",
    seq([
      gen,
      rw([thm("se_sealed")]),
      @tactics.disch_then(
        se_open(["(body : " + bs + ")"], p => {
          let le = @bool.mp(
            at("stream_sync_frame_bound", se_cfg + [buf_seen, "(flushes : Num)", "(body : " + bs + ")"]),
            @bool.conjunct1(p),
          )
          @tactics.accept_tac(
            @simp.pure_rewrite_rule(
              ths([@equal.sym(@bool.conjunct2(p)), l("LENGTH_APPEND")]),
            )(le),
          )
        }),
      ),
    ]),
    kind="theorem",
  )
}

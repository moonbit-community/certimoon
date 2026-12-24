// Put the two RLE entries in the same form as the other header
// helpers. A completed run additionally describes the old and new
// contents of its write footprint, and possibly the newly built rows.

///|
fn sd_rle_packet_vars(kind : Int32) -> Array[String] {
  let base = [word("rc")] + sd_header_regs()
  if kind == 0 {
    base
  } else {
    base + sd_run_plan_vars()[:8].to_owned()
  }
}

///|
fn sd_rle_packet_goal(phase : Int32, kind : Int32) -> @kernel.Term raise {
  let fp = "(fp : \{rty})"
  let regs = sd_header_regs()
  let built = kind == 2
  let ordinary = kind == 0
  let mem = if ordinary {
    region(sd_hdr_cells(7, regs))
  } else {
    sd_run_region(built)
    .replace_all(old=put_cell(88, "nl"), new=put_cell(88, "new88"))
    .replace_all(old=put_cell(92, "nd"), new=put_cell(92, "new92"))
    .replace_all(old=word("idx1"), new=regs[12])
    .replace_all(old=fp, new="(" + sd_rle_frame(regs) + ")")
  }
  let output = sd_hdr_output(phase).replace_all(
    old=sd_prior,
    new=if ordinary { sd_prior } else { sd_run_prior_bytes() },
  )
  let env = @list.List(sd_rle_call_env().map(t => (tm(t.1), tm(t.0))))
  let eq = @kernel.vsubst(env, tm("\{output} == (true,\{word("rc")},\{mem})"))
  let vars = if ordinary { sd_rle_frame_vars() } else { [fp] }
  let actual = @bool.list_mk_forall(@list.List(vars.map(tm)), eq)
  let sides = if ordinary {
    []
  } else {
    (sd_run_effect(built)[:6].to_owned() + sd_run_effect(built)[9:].to_owned()).map(t => {
        @equal.rhs(
          @kernel.concl(
            @simp.pure_rewrite_conv(ths([thm("sd_cell_val")]))(
              sd_rle_subst(tm(t)),
            ),
          ),
        )
      },
    )
  }
  let post = @basics.dest_conj(
      sd_rle_next_need(if ordinary { "bad" } else { "run" }, built),
    ).1
  let image = tm("sd_header_image(\{sd_header_image_args().join(",")})")
  let conclusion = tm("sd_read_move(\{sd_move_args().join(",")})")
  let progress = @bool.mk_forall(
    tm("(next : \{bs})"),
    @bool.mk_imp(@bool.mk_conj(image, post), conclusion),
  )
  let claim = @bool.list_mk_conj(@list.List([actual] + sides + [progress]))
  @bool.list_mk_exists(@list.List(sd_rle_packet_vars(kind).map(tm)), claim)
}

///|
fn sd_rle_packet_plain(
  goals : Array[@kernel.Term],
  path : String,
  read : @kernel.Thm,
) -> @kernel.Thm raise {
  let rc = word(if path == "bad" { "word(11)" } else { "word(0)" })
  let ws = sd_rle_args(path, rc)
  let proof = sd_under(
    goals[0],
    [],
    seq([seq(ws.map(t => @tactics.exists_tac(t))), @tactics.accept_tac(read)]),
  )
  sd_run_pick(goals, 0, proof)
}

///|
fn sd_rle_packet_run(
  goals : Array[@kernel.Term],
  read : @kernel.Thm,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let (call, context) = @bool.conj_pair(read)
  let view = "(view : \{bs})"
  let buf = "(buf : \{bs})"
  let env = sd_header_env() + [("(c : \{bs})", sd_token_slice())]
  let plan = @simp.pure_rewrite_rule(ths([thm("sd_cell_val")]))(
    sd_instance("sd_run_plan", env),
  )
  sd_recover(context, body => {
    let data = sd_rle_context(sd_fields(body)) + facts
    let solve = (g : @kernel.Term) => sd_arithmetic(sd_numbers(data), g)
    let width = sd_apply(
      at("sd_width_slice", [view, "256", "320", "(lens : \{sd_ns})"]),
      data,
      solve~,
    )
    let slice = sd_fill(
      tm("take(320,drop(256,\{view})) == \{buf}"),
      data,
      solve,
    )
    let widths = @equal.subs(
      ths([slice]),
      @kernel.eq_mp(@equal.sym(width), data[21]),
    )
    let cases = sd_apply(plan, data + [widths], solve~)
    sd_disjoin(cases, 0, (j, branch_) => {
      sd_recover(branch_, work => {
        let passed = sd_apply(sd_instance("sd_rle_pass_\{j}", []), [body, work])
        let d = sd_fields(work)
        let kind = if j < 2 { 1 } else { 2 }
        let fp = "(fp : \{rty})"
        let actual = @bool.specl(
          @list.List(
            [
              sd_run_prior_bytes(),
              sd_old_run,
              sd_padding,
              sd_ll,
              sd_dd,
              sd_lwidth,
              sd_dwidth,
              fp,
            ].map(tm),
          ),
          call,
        )
        let eq = @bool.gen(
          tm(fp),
          @simp.pure_rewrite_rule(ths(d[6:9].to_owned()))(actual),
        )
        let ws = sd_rle_args("run", word("rc")) +
          sd_run_plan_vars()[:8].to_owned().map(tm)
        let proof = sd_under(
          goals[kind],
          [],
          seq([
            seq(ws.map(t => @tactics.exists_tac(t))),
            g => {
              @tactics.accept_tac(
                sd_fill(g.1, d + [eq, passed], t => {
                  raise Failure("missing packet " + @logic.show(t))
                }),
              )(g)
            },
          ]),
        )
        sd_run_pick(goals, kind, proof)
      })
    })
  })
}

///|
fn sd_rle_packet(phase : Int32) -> Unit raise {
  let point = sd_instance("sd_" + sd_hdr_name(phase) + "_point", [])
  let sides = tm(
    "val(\{word("p")})+40960 <= 4294967296 && LENGTH(\{sd_lrows}) == 768 && LENGTH(\{sd_drows}) == 256 && " +
    "LENGTH((buf : \{bs})) == 320 && take(320,drop(256,(view : \{bs}))) == buf",
  )
  let pre = @bool.mk_conj(@basics.dest_imp(@kernel.concl(point)).0, sides)
  let facts = sd_flat(@kernel.assume_rule(pre))
  let inputs = sd_fields(sd_apply(point, facts))
  let paths = sd_rle_paths(phase)
  let goals = Array::makei(3, i => sd_rle_packet_goal(phase, i))
  let result = sd_disjoin(inputs.last().unwrap(), 0, (j, h) => {
    sd_recover(h, read => {
      if paths[j] == "run" {
        sd_rle_packet_run(goals, read, facts)
      } else {
        sd_rle_packet_plain(goals, paths[j], read)
      }
    })
  })
  let data = inputs[:inputs.length() - 1].to_owned()
  let done = @bool.gen_all(@bool.disch(pre, @bool.conj(sd_pack(data), result)))
  sd_closed("sd_rle_dispatch_response_\{phase}", @kernel.concl(done), done)
}

///|
fn sd_rle_repeat_packet() -> Unit raise {
  sd_rle_packet(8)
}

///|
fn sd_rle_symbol_packet() -> Unit raise {
  sd_rle_packet(7)
}

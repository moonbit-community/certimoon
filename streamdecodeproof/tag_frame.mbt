// The five fixed fills share the same 320 bytes as a dynamic alphabet.
// Keep their exact boundaries for the call and rejoin the two alphabets
// when the table builder returns.

///|
fn sd_fixed_runs() -> Array[String] {
  Array::makei(5, i => "(run\{i} : \{bs})")
}

///|
fn sd_tag_split() -> Unit raise {
  let src = sd_work_parts()[2]
  let vars = sd_fixed_runs()
  let p = word("p")
  let lens = vars
    .mapi((i, v) => "LENGTH(\{v}) == \{sd_fx_runs[i].1}")
    .join(" && ")
  let ranges = sd_fx_runs.map(t => (t.0 - 256, t.1))
  let ws = ranges.map(t => "take(\{t.1},drop(\{t.0},\{src}))")
  let pre = tm("LENGTH(\{src}) == 320")
  let data = tm("\{lens} && \{src} == \{sd_pack_bytes(vars)}")
  let ex = @bool.list_mk_exists(@list.List(vars.map(tm)), data)
  let slices = ranges.map(t => {
    sd_fact(
      "bulk_slice_length",
      [src, t.0.to_string(), t.1.to_string()],
      @int.asm_arith_tac,
    )
  })
  let joins = ranges.map(t => {
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      @simp.pure_rewrite_rule(ths([thm("sd_drop_twice")]))(
        at("bulk_join", ["drop(\{t.0},\{src})", t.1.to_string()]),
      ),
    )
  })
  let goal = @bool.mk_forall(tm(src), @bool.mk_imp(pre, ex))
  let _ = @logic.lemma_term(
    "sd_tag_split",
    goal,
    seq([
      gen,
      @tactics.disch_tac,
      sd_witness(ws),
      seq(slices),
      @logic.have(
        "drop(320,\{src}) == NIL",
        seq([
          rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL")), thm("length_drop")]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.mp_tac(joins[4]),
      arw([@lists.thm("APPEND_NIL")]),
      @tactics.disch_tac,
      arw(joins[:4].to_owned()),
      rw([@wasm.thm("drop")]),
    ]),
  )
  let fields = vars.mapi((i, v) => "pts(val(\{p})+\{sd_fx_runs[i].0},\{v})")
  let star = fields[:4]
    .to_owned()
    .rev_fold(init=fields[4], (t, h) => "star(\{h},\{t})")
  sd_all(
    "sd_tag_heap",
    "\{lens} && \{src} == \{sd_pack_bytes(vars)} → pts(val(\{p})+256,\{src}) == \{star}",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([thm("pts_split"), @equal.gsym(@arith.thm("ADD_ASSOC"))]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
}

///|
fn sd_fixed_raw() -> String {
  "APPEND(\{sd_fx_left()},\{sd_fx_fill(4)})"
}

///|
fn sd_fixed_layout() -> Unit raise {
  let p = word("p")
  let raw = sd_fixed_raw()
  let left = sd_fx_left()
  let dist = sd_fx_fill(4)
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let _ = lemma(
    "sd_fixed_layout",
    "∀ p : Word[32], LENGTH(\{raw}) == 320 && pts(val(\{p})+256,\{raw}) == star(pts(val(p)+256,\{left}),pts(val(p)+544,\{dist})) && " +
    "sd_widths(\{raw},0,APPEND(fixed_litlen_lengths,fixed_dist_lengths))",
    seq([
      gen,
      @tactics.mp_tac(
        at("sd_widths_append", [
          left, dist, "fixed_litlen_lengths", "fixed_dist_lengths",
        ]),
      ),
      rw([
        thm("sd_fixed_widths"),
        thm("sd_fixed_sizes"),
        @lists.thm("LENGTH_APPEND"),
        @lists.thm("LENGTH_REPLICATE"),
      ]),
      calc,
      rw([]),
      @tactics.disch_tac,
      arw([]),
      @tactics.conv_tac(
        @equal.land_conv(@simp.pure_once_rewrite_conv(ths([thm("pts_split")]))),
      ),
      rw([
        @lists.thm("LENGTH_APPEND"),
        @lists.thm("LENGTH_REPLICATE"),
        @equal.gsym(@arith.thm("ADD_ASSOC")),
      ]),
      calc,
      rw([]),
    ]),
  )
  let w = word("word(536)")
  let _ = lemma(
    "sd_tag_address",
    "∀ p : Word[32], val(p)+40960 <= 4294967296 → val(word_add(p,word(536))) == val(p)+536",
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.mp_tac(at("val_add_nowrap", [p, w])),
      rw([@words.word_reduce_conv(tm("val(\{w})"))]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_made_rows() -> Array[String] {
  ["(madeL : \{bs})", "(madeR : \{bs})"]
}

///|
fn sd_made_sizes() -> Array[@kernel.Thm] raise {
  sd_made_rows().mapi((i, x) => {
    @kernel.assume_rule(
      tm("LENGTH(\{x}) == " + (if i == 0 { "768" } else { "256" })),
    )
  })
}

///|
fn sd_cover_header_tag() -> Unit raise {
  sd_header_cover_rule(2, (target, old, inputs, guard_) => {
    let frame = sd_work_frame([256, 4096, 5120])
    let env = [(sd_lrows, sd_work_parts()[7]), (sd_drows, sd_work_parts()[9])]
    sd_recover(@bool.mp(at("sd_payload_unpack", [sd_xs]), inputs[0]), payload => {
      let info = sd_fields(payload)
      sd_recover(@bool.mp(@bool.spec_all(thm("sd_work_unpack")), info[0]), parts_ => {
        let data = info + sd_fields(parts_)
        let prior = sd_work_access(
          sd_phase_cells(word("r10"), sd_parts32()),
          sd_work_parts(),
          data,
        )
        sd_recover(@bool.mp(@bool.spec_all(thm("sd_tag_split")), data[5]), runs => {
          let sides = sd_fields(runs)
          let split = sd_apply(sd_instance("sd_tag_heap", []), sides)
          let addresses = @bool.mp(at("sd_tag_address", [word("p")]), inputs[2])
          let f = sd_header_open(2, frame, old, inputs, info, [guard_], env, [])
          let checks = sides[:5].to_owned() + [data[10], data[12]]
          let before = [prior[1], split, addresses]
          sd_disjoin(f[2], 0, (j, h) => {
            sd_recover(h, helper => {
              let given = sd_fields(helper)
              if j == 0 {
                return sd_header_close(
                  2,
                  10,
                  target,
                  inputs,
                  info,
                  guard_,
                  f[0],
                  f[1],
                  frame,
                  env,
                  sd_parts32()[30],
                  checks,
                  before,
                  before,
                  given[0],
                  given[1],
                )
              }
              let fresh = sd_work_parts()
              fresh[2] = sd_fixed_raw()
              fresh[7] = sd_made_rows()[0]
              fresh[9] = sd_made_rows()[1]
              let scratch = sd_scratch_bytes(fresh)
              let cells = sd_header_return_cells(scratch)
              let ll = "fixed_litlen_lengths"
              let dd = "fixed_dist_lengths"
              let layout = sd_fields(@bool.spec_all(thm("sd_fixed_layout")))
              let rows = sd_made_sizes() +
                [ll, dd].mapi((i, x) => {
                  @kernel.assume_rule(
                    tm("sd_canonical(\{sd_made_rows()[i]},0,\{x},15)"),
                  )
                })
              let after = sd_work_access(cells, fresh, data + rows + layout)
              let size = sd_fields(
                  sd_apply(
                    sd_instance(
                      "sd_payload_ranges",
                      sd_parts32().mapi((i, w) => (w, cells[i])),
                    ),
                    data + [after[0]],
                  ),
                )[0]
              let slices = sd_apply(
                at("sd_alphabet_slices", [sd_bytes32(cells), ll, dd]),
                [],
                solve=g => {
                  sd_arithmetic([size] + sd_fields(thm("sd_fixed_sizes")), g)
                },
              )
              let alphabets = @kernel.eq_mp(
                @equal.sym(slices),
                sd_under(
                  @equal.rhs(@kernel.concl(slices)),
                  [],
                  rw([thm("sd_fixed_valid")] + after + rows + layout),
                ),
              )
              sd_header_close(
                2,
                10,
                target,
                inputs,
                info,
                guard_,
                f[0],
                f[1],
                frame,
                env,
                scratch,
                [after[0], alphabets, given[1]],
                before,
                [after[1], layout[1]],
                given[0],
                given[2],
                built=sd_made_rows(),
                checks~,
              )
            })
          })
        })
      })
    })
  })
}

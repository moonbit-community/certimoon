// Frame the two sides of all three spans and lift the stored-byte
// transition through the dispatcher. The caller fixes the memory size
// in its outside-frame assertion.

///|
fn sd_stored_span_facts(
  facts : Array[@kernel.Thm],
  k : String,
) -> Array[@kernel.Thm] raise {
  let n = "val(\{k})"
  let ms = "mem_length(\{sd_memory})"
  let numeric = facts.filter(t => {
    let tag = @logic.head_name(@kernel.concl(t))
    tag == "<" ||
    tag == "<=" ||
    (tag == "=" && @logic.head_name(@equal.lhs(@kernel.concl(t))) == "val")
  })
  let by_num = g => sd_arithmetic(numeric, g)
  let spans = []
  let y = "(y : \{bs})"
  let dst = "(dst0 : \{bs})"
  let size = sd_apply(
    at("sd_dst_length", [dst, word("off"), word("cap"), y]),
    facts,
    solve=by_num,
  )
  let post = sd_apply(
    sd_instance("sd_stored_dest_bytes", [
      ("(k : Num)", n),
      ("(b : \{bs})", sd_stored_data(n)),
    ]),
    facts,
    solve=by_num,
  )
  for j, (a, x, i) in sd_store_slices() {
    let rule = if j == 1 {
      at("sd_store_ring_span", [word("p"), word("c60"), n, ms])
    } else {
      let regs = if j == 0 { ["dst", "off", "c4"] } else { ["src", "i", "c0"] }
      at(
        "sd_store_span",
        regs.map(word) +
        [n, if j == 0 { "LENGTH(\{dst})" } else { "LENGTH(\{x})" }, ms],
      )
    }
    let args = [a, x, i, n]
    let span = sd_apply(rule, facts, solve=by_num)
    let limit = sd_under(
      tm("(\{i})+\{n} <= LENGTH(\{x})"),
      numeric,
      seq([
        rw([size] + facts.filter(u => @logic.eq_of(@kernel.concl(u), "LENGTH"))),
        @int.asm_arith_tac,
      ]),
    )
    let len = @bool.mp(at("bulk_slice_length", [x, i, n]), limit)
    spans.push(span)
    spans.push(len)
    spans.push(@bool.mp(at("bulk_focus", args), limit))
    if j != 2 {
      let update = sd_apply(
        at("bulk_splice", args + [sd_stored_data(n)]),
        facts,
        solve=g => sd_arithmetic([limit], g),
      )
      spans.push(
        if j == 0 {
          @equal.subs(ths([@equal.sym(post)]), update)
        } else {
          update
        },
      )
    }
  }
  spans
}

///|
fn sd_stored_cover() -> Unit raise {
  let k = sd_emit_count("stored")
  let n = "val(\{k})"
  let y = "(y : \{bs})"
  let fp = "(fp : \{rty})"
  let subst = @list.List([(tm(sd_heap_frame), tm(fp))])
  let fresh = sd_after_cells(false, true, k, sd_stored_window(n))
  let args = sd_point_args()
  args[2] = "sd_write(\{sd_xs},12,\{word("r10")})"
  let ms = "mem_length(\{sd_memory})"
  let pre = tm(
    "sd_point(\{args.join(",")}) && 40960 <= LENGTH(\{sd_xs}) && val(\{word("p")})+40960 <= 4294967296 && " +
    "val(\{word("dst")})+LENGTH((dst0 : \{bs})) <= 4294967296 && LENGTH(dst0) < 2147483648 && val(\{word("off")})+val(\{word("cap")}) <= LENGTH(dst0) && " +
    "LENGTH(\{y}) < val(cap) && val(\{word("r10")}) == 4 && LENGTH(\{args[7]}) < val(n) && " +
    "val(\{word("src")})+LENGTH((input : \{bs})) <= 4294967296 && LENGTH(input) < 2147483648 && val(\{word("i")})+val(n) <= LENGTH(input) && " +
    "chunk == take(val(n),drop(val(i),input)) && val(p)+40960 <= \{ms} && val(dst)+LENGTH(dst0) <= \{ms} && val(src)+LENGTH(input) <= \{ms}",
  )
  let name = "sd_case_stored_copy_pass"
  let claim0 = sd_case_target(
    name,
    sd_exp_view(sd_dispatch_regs(), [], region(sd_live_cells(sd_xs, y))),
  )
  let claim = @equal.rhs(
    @kernel.concl(sd_beta()(@kernel.vsubst(subst, claim0))),
  )
  let given = sd_fields(@kernel.assume_rule(pre))
  let bounds = sd_arithmetic(
    [given[4], given[5], given[10], given[11]],
    tm("val(\{word("cap")}) < 2147483648 && val(\{word("n")}) < 2147483648"),
  )
  let result = sd_recover(
    @bool.mp(at("sd_payload_unpack", [sd_xs]), given[1]),
    payload => {
      let info = sd_fields(payload)
      let facts = given.map(
          @simp.pure_rewrite_rule(ths([info[2], thm("sd_payload_phase")])),
        ) +
        info +
        sd_fields(bounds)
      let update = sd_fields(
        sd_apply(@bool.spec_all(thm("sd_transfer_stored")), facts),
      )
      let data = facts + update
      let addresses = @bool.mp(
        at("sd_payload_addresses", [word("p")]),
        given[2],
      )
      let sides = sd_store_slices().map(p => sd_stored_side(p.0, p.1, p.2, n))
      let keep = sd_payload_frame(
        sd_output_offsets(true, false) + [8192],
        [0, 2, 4],
        sides,
      ).replace_all(old=fp, new="(" + sd_heap_frame + ")")
      let ws = sd_store_slices().mapi((j, t) => {
        let key = if j == 2 { "data" } else { "old\{j}" }
        ("(\{key} : \{bs})", "take(\{n},drop(\{t.2},\{t.1}))")
      })
      let witnesses = sd_case_witnesses(name, [(fp, keep)] + ws)
      let before = sd_split_payload(sd_parts32(), data)
      let after = sd_split_payload(fresh, data)
      let spans = sd_stored_span_facts(data, k)
      let rules = [
          @equal.gsym(thm("sd_min32")),
          addresses,
          thm("st"),
          thm("sd_star_frame_pure"),
          thm("star_pure_r"),
          @class.thm("ETA_AX"),
        ] +
        sd_stars()
      let left = [info[2], before, spans[2], spans[6], spans[10]]
      let right = [after, spans[3], spans[7], spans[10]]
      let fix = [spans[0], spans[1], spans[4], spans[5], spans[8], spans[9]]
      sd_recover(update[update.length() - 1], step => {
        let jump : @tactics.Tactic = g => {
          let proof = sd_jump_output(g.1, facts[0], step, sd_bytes32(fresh), [
            update[5],
            update[11],
          ])
          let back = normal(@kernel.inst_rule(subst, proof))
          let open_ = @simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(
            back,
          )
          let deduce = @simp.rewrite_rule(ths(right + rules))(open_)
          seq([
            @simp.pure_once_rewrite_tac(ths([thm("sd_entails")])),
            gen,
            @tactics.disch_then(u => {
              let actual = @simp.rewrite_rule(ths(fix + rules))(u)
              let proof = @tactics.match_mp_tac(deduce)
              seq([
                proof,
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.first(
                  @list.List(sd_flat(actual).map(t => @tactics.accept_tac(t))),
                ),
              ])
            }),
          ])(g)
        }
        let numeric = [given[6], given[7], given[8], update[0], update[1]]
        sd_under(
          claim,
          [],
          seq([
            @simp.pure_once_rewrite_tac(ths([thm("sd_entails")])),
            gen,
            @tactics.disch_then(t => {
              let old = @simp.rewrite_rule(ths(left + rules))(t)
              seq(sd_flat(old).map(u => @tactics.assume_tac(u)))
            }),
            rw([thm(name)]),
            witnesses,
            @logic.beta_goal(),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                seq([
                  @tactics.repeat_tac(@tactics.conj_tac),
                  @tactics.try_tac(@logic.solve(rw([thm("sd_entails")]))),
                  rw([@equal.gsym(thm("sd_min32"))]),
                  jump,
                ]),
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    seq([
                      seq(numeric.map(u => @tactics.assume_tac(u))),
                      rw([
                        thm("wasm_bool_zero"),
                        @equal.gsym(@words.thm("VAL_EQ")),
                      ]),
                      @tactics.conv_tac(@words.word_reduce_conv),
                      @int.asm_arith_tac,
                    ]),
                    seq([
                      rw(fix + rules),
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.try_tac(
                        @logic.solve(
                          @tactics.first_assum(t => @tactics.accept_tac(t)),
                        ),
                      ),
                      arw(fix),
                    ]),
                  ]),
                ),
              ]),
            ),
          ]),
        )
      })
    },
  )
  let proof = @bool.gen_all(@bool.disch(pre, result))
  assert_true(@kernel.hyp(proof).is_empty())
  @logic.record("sd_cover_stored_copy_pass", proof, kind="theorem")
}

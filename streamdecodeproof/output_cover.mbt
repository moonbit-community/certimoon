// Supply the path's existential heap frame and close the continuation
// with the same sd_family as the caller. Read the scratch registers
// straight from the proved postcondition of the native path.

///|
fn sd_case_target(name : String, before : @kernel.Term) -> @kernel.Term raise {
  let sa = @logic.sassn
  let jump = "sd_lower(sd_family(\{sd_family_params().join(",")}), (rank : Num))"
  let target = tm("\{name}((ret : \{sa}),(after : \{sa}),\{jump})")
  @basics.list_mk_icomb("sd_entails", @list.List([before, target]))
}

///|
fn sd_case_witnesses(
  name : String,
  replacements : Array[(String, String)],
) -> @tactics.Tactic raise {
  let pred = @basics.strip_abs(
      @equal.rhs(@basics.strip_forall(@kernel.concl(thm(name))).1),
    ).1
  let env = replacements.map(pair => (tm(pair.1), tm(pair.0)))
  let vars = @basics.strip_exists(pred).0
  seq(
    vars
    .to_array()
    .map(v => @tactics.exists_tac(@kernel.vsubst(@list.List(env), v))),
  )
}

///|
fn sd_jump_output(
  goal : @kernel.Term,
  point : @kernel.Thm,
  step : @kernel.Thm,
  raw : String,
  progress : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let regs = @basics.dest_list(parts(parts(goal)[0])[1]).to_array()
  let args = parts(@kernel.concl(step))
  let old = parts(@kernel.concl(point))[2]
  let subst = sd_dispatch_locals().mapi((i, name) => {
      (@kernel.rand(@kernel.rand(regs[8 + i])), tm(word(name)))
    }) +
    [
      (old, tm("(view : \{bs})")),
      (args[3], tm("(chunk : \{bs})")),
      (tm(raw), tm(sd_xs)),
      (args[7], tm("(a : \{bs})")),
      (args[8], tm("(b : \{bs})")),
      (args[9], tm("(u : StreamDecState)")),
      (args[10], tm("(k : Num)")),
    ]
  let back = @kernel.inst_rule(
    @list.List(subst),
    @bool.spec_all(thm("sd_point_backedge")),
  )
  let phase = @simp.pure_rewrite_rule(ths([thm("sd_payload_phase")]))(back)
  let calc = [
    thm("sd_payload_cells"),
    @lists.thm("LENGTH_APPEND"),
    @lists.thm("LENGTH"),
    @arith.thm("ADD_CLAUSES"),
  ]
  sd_apply(phase, [point, step], solve=g => {
    sd_under(g, progress, seq([rw(calc), @int.asm_arith_tac]))
  })
}

///|
fn sd_emit_cover(path : String) -> Unit raise {
  let lit = path == "literal"
  let k = sd_emit_count(path)
  let run = sd_run_expr(lit)
  let fresh = sd_after_cells(lit, false, k, "FST(\{run})")
  let y = "(y : \{bs})"
  let args = sd_point_args()
  args[2] = "sd_write(\{sd_xs},12,\{word("r10")})"
  let pre = tm(
    "sd_point(\{args.join(",")}) && 40960 <= LENGTH(\{sd_xs}) && val(\{word("p")})+40960 <= 4294967296 && " +
    "val(\{word("dst")})+LENGTH((dst0 : \{bs})) <= 4294967296 && LENGTH(dst0) < 2147483648 && val(\{word("off")})+val(\{word("cap")}) <= LENGTH(dst0) && " +
    "LENGTH(\{y}) < val(cap) && val(\{word("r10")}) == \{if lit {8} else {9}}" +
    (if lit { " && sd_at(\{sd_xs},108) == 1" } else { "" }),
  )
  let name = "sd_case_" + path + "_emit_pass"
  let claim = sd_case_target(
    name,
    sd_exp_view(sd_dispatch_regs(), [], sd_raw_mem(sd_xs, y)),
  )
  let given = sd_fields(@kernel.assume_rule(pre))
  let bounds = sd_arithmetic(
    [given[4], given[5]],
    tm("val(\{word("cap")}) < 2147483648"),
  )
  let unpack = @bool.mp(at("sd_payload_unpack", [sd_xs]), given[1])
  let result = sd_recover(unpack, payload => {
    let info = sd_fields(payload)
    let facts = given.map(
        @simp.pure_rewrite_rule(
          ths([info[2], thm("sd_payload_phase"), thm("sd_payload_cells")]),
        ),
      ) +
      info +
      [bounds]
    let update = sd_apply(@bool.spec_all(thm("sd_transfer_" + path)), facts)
    let (nums, buffer) = @bool.conj_pair(update)
    let (len, bytes) = @bool.conj_pair(buffer)
    let data = facts + sd_fields(nums) + [len]
    let limits = sd_apply(
      sd_instance("sd_output_limits", [(word("k"), k)]),
      data,
    )
    let addresses = @bool.mp(at("sd_payload_addresses", [word("p")]), given[2])
    let keep = sd_payload_frame(
      sd_output_offsets(false, lit) + [8192],
      [0, 2],
      [],
    ).replace_all(old="(fp : \{rty})", new="(" + sd_raw_frame + ")")
    let witnesses = sd_case_witnesses(name, [
      ("(fp : \{rty})", keep),
      ("(buf : \{bs})", sd_dst_image(y)),
    ])
    let before = sd_split_payload(sd_parts32(), data)
    let after = sd_split_payload(fresh, data)
    sd_recover(bytes, pair => {
      let parts_ = sd_fields(pair)
      sd_recover(parts_[2], step => {
        let common = [
            @equal.gsym(thm("sd_min32")),
            limits,
            addresses,
            @class.thm("ETA_AX"),
          ] +
          sd_stars()
        let jump : @tactics.Tactic = g => {
          let back = sd_jump_output(g.1, facts[0], step, sd_bytes32(fresh), [
            parts_[0],
            sd_fields(nums)[5],
          ])
          let ready = @simp.rewrite_rule(ths([after] + common))(back)
          seq([rw([parts_[1]] + common), @tactics.accept_tac(ready)])(g)
        }
        let numeric = [
          facts[6],
          facts[7],
          sd_fields(nums)[1],
          sd_fields(nums)[4],
        ]
        sd_under(
          claim,
          [],
          seq([
            @simp.pure_once_rewrite_tac(ths([thm("sd_entails")])),
            gen,
            @tactics.disch_then(t => {
              @tactics.assume_tac(
                @simp.rewrite_rule(ths([info[2], before] + common))(t),
              )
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
                      rw(common),
                      @tactics.first_assum(t => @tactics.accept_tac(t)),
                    ]),
                  ]),
                ),
              ]),
            ),
          ]),
        )
      })
    })
  })
  let proof = @bool.gen_all(@bool.disch(pre, result))
  assert_true(@kernel.hyp(proof).is_empty())
  @logic.record("sd_cover_" + path + "_emit_pass", proof, kind="theorem")
}

///|
fn sd_cover_literal_emit() -> Unit raise {
  sd_emit_cover("literal")
}

///|
fn sd_cover_match_emit() -> Unit raise {
  sd_emit_cover("match")
}

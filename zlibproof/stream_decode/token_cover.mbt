// Rewrite the concrete words once, then cover the unified fast+slow token pass
// (`sd_case_parse_token_pass`, index 8): on `fast_tokens == 1` lift `sd_ft_one`
// via `sd_fast_point_step`; on `fast_tokens == 0` lift the slow `token` fallback
// via `sd_token_point_step` (for both starved `post_target` and live `jump_target`).

///|
fn sd_parse_premises(
  ready : @kernel.Term,
  old : @kernel.Thm,
) -> Array[@kernel.Thm] raise {
  let inputs = sd_fields(@kernel.assume_rule(ready))
  let chunk = tm("take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))")
  let last = tm("val(\{word("eof")}) == 1")
  let chunk_eq = @kernel.refl(chunk)
  let last_eq = @kernel.refl(last)
  let slice = sd_fields(
    sd_apply(
      @kernel.inst_rule(
        @list.List([(chunk, tm("(chunk : \{bs})")), (last, tm("(last : Bool)"))]),
        @bool.spec_all(thm("sd_dispatch_slice")),
      ),
      inputs + [chunk_eq, last_eq],
    ),
  )
  let room = sd_fields(
    sd_apply(
      @bool.spec_all(thm("sd_dispatch_room")),
      inputs + sd_unfold("sd_point", old),
    ),
  )
  let bound = sd_arithmetic(
    [room[0]] + sd_unfold("sd_room", room[1]),
    tm("val(\{word("p")})+40960 <= 4294967296"),
  )
  [room[0], room[1], bound] + slice + [chunk_eq] + inputs
}

///|
fn sd_token_cover(
  guard_ : @kernel.Term,
  target : @kernel.Term,
  old : @kernel.Thm,
  inputs : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let fp = "(fp : \{rty})"
  let chunk = "take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))"
  let view = sd_bytes32(sd_phase_cells(word("r10"), sd_parts32()))
  let dst_y = sd_dst_image("(y : \{bs})")
  let buf = "take(val(\{word("cap")}),drop(val(\{word("off")}),\{dst_y}))"
  let llroot = "take(1024,drop(1928,(scratch : \{bs})))"
  let droot = "take(128,drop(2952,(scratch : \{bs})))"
  let ll1 = "(llroot1 : \{bs})"
  let dd1 = "(droot1 : \{bs})"
  let rows = sd_rows_data()
  let dst_sides = "star(pts(val(\{word("dst")}),take(val(\{word("off")}),(dst0 : \{bs}))),pts(val(dst)+val(off)+val(\{word("cap")}),drop(val(off)+val(cap),dst0)))"
  let keep = sd_payload_frame(sd_tok_offsets + [4, 40, 60, 120, 8192], [0, 1, 2], [
    sd_parse_sides(),
    dst_sides,
    sd_fast_rows_frame("val(\{word("p")})", sd_parts32()[30]),
  ]).replace_all(old=fp, new="(" + sd_raw_frame + ")")
  let tok_keep = (llr : String, ddr : String) =>
    "sd_tok_keep_fast(\{word("p")},\{word("dst")},\{word("off")},\{word("c4")},\{word("c40")},\{word("c60")},\{llr},\{ddr},(ring : \{bs}),\{buf})"
  let tok_fp = (llr : String, ddr : String) =>
    "((gs : List[Value]) => (ms : Num) => star(\{tok_keep(llr, ddr)},(\{keep})(gs,ms)))"
  let guards = sd_fields(@kernel.assume_rule(guard_))
  let addrs = ["sd_parse_addresses", "sd_payload_addresses"].map(s => {
    @bool.mp(at(s, [word("p")]), inputs[2])
  })
  let input = sd_fields(
    sd_apply(
      sd_instance("sd_parse_slice", [("(chunk : \{bs})", chunk)]),
      inputs,
    ),
  )
  let src_bound = sd_arithmetic(
    inputs,
    tm("val(\{word("src")})+val(\{word("i")})+val(\{word("n")}) <= 4294967296"),
  )
  let dst_bound = sd_arithmetic(
    inputs,
    tm("val(\{word("dst")})+val(\{word("off")})+val(\{word("cap")}) <= 4294967296"),
  )
  let result = sd_recover(
    @bool.mp(at("sd_payload_unpack", [sd_xs]), inputs[0]),
    payload => {
      let info = sd_fields(payload)
      let read = @simp.pure_rewrite_rule(
        ths([info[2], thm("sd_payload_phase"), thm("sd_payload_cells")]),
      )
      let opened = read(old)
      let phase = guards.map(read)
      let cell12 = @simp.pure_rewrite_conv(ths([thm("sd_payload_cells")]))(
        tm("sd_at(\{view},12)"),
      )
      let at12 = @kernel.trans(cell12, phase[0])
      let cell108 = @simp.pure_rewrite_conv(ths([thm("sd_payload_cells")]))(
        tm("sd_at(\{view},108)"),
      )
      let at108 = @simp.pure_rewrite_rule(ths([@equal.sym(cell108)]))(phase[1])
      let tables_fast = sd_fields(
        sd_apply(sd_instance("sd_token_tables_fast", []), info),
      )
      let dst_foc = sd_fields(
        sd_apply(
          sd_instance("sd_dst_focus", [
            ("(offw : Word[32])", word("off")),
            ("(capw : Word[32])", word("cap")),
          ]),
          sd_unfold("sd_point", opened) + inputs,
        ),
      )
      let ranges = sd_fields(
        sd_apply(
          sd_instance("sd_payload_ranges", [(word("c12"), word("r10"))]),
          info,
        ),
      )
      let original = sd_fields(
        sd_apply(sd_instance("sd_payload_ranges", []), info),
      )
      let len = sd_arithmetic([ranges[0]], tm("40960 <= LENGTH(\{view})"))
      let slices = sd_apply(
        sd_instance("sd_token_table_view", [("(view : \{bs})", view)]),
        ranges + [len],
      )
      let guard_inst = sd_instance("sd_point_fast_guard", [
        ("(view : \{bs})", view),
        ("(chunk : \{bs})", chunk),
        ("(buf : \{bs})", buf),
        ("(llroot : \{bs})", llroot),
        ("(droot : \{bs})", droot),
        ("(left : \{bs})", rows[0]),
        ("(right : \{bs})", rows[1]),
      ])
      let guard_ex = sd_apply(
        guard_inst,
        [opened, len, at12, at108, @equal.sym(inputs[3]), dst_foc[0]] +
        tables_fast[:4].to_owned() +
        [info[1]] +
        sd_fields(slices) +
        [ranges[3], inputs[2], src_bound, dst_bound],
      )
      // Instantiate sd_token_point_step once for symbolic (llroot1, droot1)
      let rule = normal(
        sd_instance("sd_token_point_step", [
          ("(view : \{bs})", view),
          ("(chunk : \{bs})", chunk),
          (fp, tok_fp(ll1, dd1)),
        ]),
      )
      let inst = @simp.pure_rewrite_rule(
        ths([thm("sd_payload_cells"), @words.thm("WORD_VAL"), slices]),
      )(rule)
      let (limits, tok_proof) = @bool.conj_pair(
        sd_apply(inst, [opened, len] + phase + inputs),
      )
      let heap_defs = [
        thm("sd_ft_tok_rest"),
        thm("sd_ft_rest"),
        thm("sd_fl_cells_40_56"),
        thm("sd_fl_cells_tail"),
        thm("sd_ft_io"),
        thm("sd_tok_extra"),
        thm("sd_tok_keep_fast"),
        thm("st"),
        thm("sd_star_frame_pure"),
        thm("star_pure_r"),
        @class.thm("ETA_AX"),
      ] + addrs + sd_stars()
      let before = [
          info[2],
          sd_split_payload(sd_parts32(), info),
          tables_fast[4],
          input[1],
          dst_foc[3],
        ] + heap_defs
      let nums = sd_fields(limits) +
        [inputs[3], input[0], tables_fast[2], tables_fast[3], inputs[2]]
      let name = "sd_case_parse_token_pass"
      let choice = @basics.list_mk_icomb(name, @list.List(parts(parts(target)[1])))
      let claim = @basics.list_mk_icomb(
        "sd_entails",
        @list.List([parts(target)[0], choice]),
      )
      sd_recover(guard_ex, fg => {
        let fgs = sd_fields(fg)
        let ft_guard_ok = @simp.pure_rewrite_rule(
          ths([thm("sd_payload_cells"), @words.thm("WORD_VAL")]),
        )(fgs[4])
        let env = [
            (fp, keep),
            ("(input : \{bs})", chunk),
            ("(buf : \{bs})", buf),
            ("(llroot : \{bs})", llroot),
            ("(droot : \{bs})", droot),
            (sd_lrows, rows[0]),
            (sd_drows, rows[1]),
          ] +
          sd_tok_initial.mapi((i, w) => (w, word("c\{sd_tok_offsets[i]}")))
        let witnesses = sd_case_witnesses(name, env)
        // Build slow-path continuation helper for arbitrary (llroot1, droot1)
        let slow_tac = (starved : Bool) =>
          (g : @tactics.Goal) => {
            // Goal is: post(vs, lc, gs, ms, h) or jump(vs, lc, gs, ms, h)
            // Extract the exact local register list and state args (vs', lc', gs', ms', h') from `st(NIL, st_regs, SND(tok_res))`!
            let mut st_regs_opt : @kernel.Term? = None
            let mut st_args_opt : Array[@kernel.Term]? = None
            for pair in g.0.to_array() {
              let c = @kernel.concl(pair.1)
              if @logic.head_name(c) == "st" {
                let ps = parts(c)
                st_regs_opt = Some(ps[1])
                st_args_opt = Some(ps[3:8].to_owned())
                break
              }
            }
            guard st_regs_opt is Some(st_regs_tok) && st_args_opt is Some(st_state_args) else {
              return @tactics.no_tac(g)
            }
            let lr_l = @kernel.assume_rule(tm("LENGTH(\{ll1}) == 1024"))
            let lr_d = @kernel.assume_rule(tm("LENGTH(\{dd1}) == 128"))
            let rep_props = sd_fields(
              sd_apply(sd_instance("sd_scratch_replace_props", []), [info[0], lr_l, lr_d]),
            )
            let reassem = sd_apply(
              sd_instance("sd_token_tables_reassemble", []),
              [info[0], lr_l, lr_d],
            )
            let fresh = sd_token_new_cells()
            fresh[30] = "sd_scratch_replace(\{sd_parts32()[30]},\{ll1},\{dd1})"
            let raw_slow = sd_bytes32(fresh)
            let new_ranges = sd_fields(
              sd_apply(
                sd_instance(
                  "sd_payload_ranges",
                  sd_parts32().mapi((i, w) => (w, fresh[i])),
                ),
                [rep_props[0], info[1]],
              ),
            )
            let room_slow = @simp.pure_rewrite_rule(
              ths([info[2], original[0], @equal.sym(new_ranges[0])]),
            )
            let bytes_slow = room_slow(inputs[0])
            let fits_slow = sd_under(
              tm("sd_room(\{word("p")},\{raw_slow})"),
              [],
              seq([
                @tactics.mp_tac(inputs[1]),
                rw([thm("sd_room"), info[2], original[0], new_ranges[0]]),
              ]),
            )
            let after_slow = [
                sd_split_payload(fresh, [rep_props[0], info[1]]),
                reassem,
                input[1],
                dst_foc[3],
              ] + heap_defs
            let snapshot = sd_apply(
              sd_instance("sd_token_payload_image", []),
              [info[0], info[1], lr_l, lr_d],
            )
            let next_slow = parts(@kernel.concl(snapshot))[1]
            let slow_thm = sd_recover(tok_proof, helper => {
              let (actual, result_) = @bool.conj_pair(helper)
              let update = @bool.mp(@bool.spec(next_slow, result_), snapshot)
              let ex = @simp.pure_once_rewrite_rule(ths([thm("sd_read_move")]))(
                update,
              )
              sd_recover(ex, moved => {
                let rc_cond = if starved {
                  tm("\{word("rc")} == word(0)")
                } else {
                  tm("!(\{word("rc")} == word(0))")
                }
                let rc_h = @kernel.assume_rule(rc_cond)
                let transition = @simp.rewrite_rule(ths([rc_h]))(moved)
                let target_sa = parts(parts(target)[1])[if starved { 1 } else { 2 }]
                let tok_t = parts(@kernel.concl(actual))[0]
                let st_regs_rc = if starved {
                  st_regs_tok
                } else {
                  @equal.rhs(
                    @kernel.concl(
                      @simp.rewrite_conv(ths([actual, @pair.thm("FST")]))(st_regs_tok),
                    ),
                  )
                }
                let st_pre_rc = @basics.list_mk_icomb(
                  "st",
                  @list.List([
                    tm("(NIL : List[Value])"),
                    st_regs_rc,
                    @basics.mk_icomb(tm("SND"), tok_t),
                  ]),
                )
                let ent_goal = @basics.list_mk_icomb(
                  "sd_entails",
                  @list.List([st_pre_rc, target_sa]),
                )
                let raw_resume = sd_parse_resume(
                  ent_goal,
                  starved,
                  opened,
                  transition,
                  raw_slow,
                  inputs + [bytes_slow],
                  phase[0],
                  fits_slow,
                )
                let open_res = @simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(
                  raw_resume,
                )
                let deduce = @simp.rewrite_rule(
                  ths([fits_slow] + after_slow),
                )(open_res)
                // Build: FST(tok_res) == word(0) [or !=] && st(NIL, st_regs_tok, SND(tok_res))(vs,lc,gs,ms,h) -> target_sa(vs,lc,gs,ms,h)
                let tok_cond = if starved {
                  @basics.mk_eq(@basics.mk_icomb(tm("FST"), tok_t), tm(word("word(0)")))
                } else {
                  @bool.mk_neg(
                    @basics.mk_eq(@basics.mk_icomb(tm("FST"), tok_t), tm(word("word(0)"))),
                  )
                }
                let hyp_st = @basics.list_mk_comb(
                  @basics.list_mk_icomb(
                    "st",
                    @list.List([
                      tm("(NIL : List[Value])"),
                      st_regs_tok,
                      @basics.mk_icomb(tm("SND"), tok_t),
                    ]),
                  ),
                  @list.List(st_state_args),
                )
                let concl_t = @basics.list_mk_comb(
                  target_sa,
                  @list.List(st_state_args),
                )
                let imp_thm = sd_under(
                  @bool.mk_imp(tok_cond, @bool.mk_imp(hyp_st, concl_t)),
                  [],
                  seq([
                    @tactics.disch_then(h_rc => {
                      let h_rc2 = @simp.rewrite_rule(ths([actual, @pair.thm("FST")]))(h_rc)
                      let ded2 = @bool.mp(@bool.disch(rc_cond, deduce), h_rc2)
                      seq([
                        @tactics.disch_then(u => {
                          let u2 = @simp.rewrite_rule(
                            ths([actual, @pair.thm("FST"), @pair.thm("SND")] + after_slow),
                          )(u)
                          seq([
                            rw([@class.thm("ETA_AX")]),
                            @tactics.match_mp_tac(ded2),
                            @tactics.repeat_tac(@tactics.conj_tac),
                            @tactics.first(
                              @list.List(sd_flat(u2).map(t => @tactics.accept_tac(t))),
                            ),
                          ])
                        }),
                      ])
                    }),
                  ]),
                )
                imp_thm
              })
            })
            let closed_slow = @bool.disch(
              tm("LENGTH(\{ll1}) == 1024"),
              @bool.disch(tm("LENGTH(\{dd1}) == 128"), slow_thm),
            )
            let step_ant = @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                @tactics.first_assum(t => @tactics.accept_tac(t)),
                @tactics.all_tac,
              ]),
            )
            seq([
              @tactics.mp_tac(closed_slow),
              step_ant,
              step_ant,
              step_ant,
              step_ant,
              @tactics.disch_then(t => @tactics.accept_tac(t)),
            ])(g)
          }
        // Fast-path continuation tactic for jump_target disj1 (sd_ft_one)
        let fast_tac : @tactics.Tactic = g => {
          // Extract the exact 15 local register witnesses from `st(NIL, fast_regs, sd_ft_one(...))`
          let mut fast_locals_opt : Array[@kernel.Term]? = None
          for pair in g.0.to_array() {
            let c = @kernel.concl(pair.1)
            if @logic.head_name(c) == "st" {
              let rlist = @basics.dest_list(parts(c)[1]).to_array()
              fast_locals_opt = Some(
                rlist[8:].to_owned().map(v => @kernel.rand(@kernel.rand(v))),
              )
              break
            }
          }
          guard fast_locals_opt is Some(fast_locals) else {
            return @tactics.no_tac(g)
          }
          let lr_l = @kernel.assume_rule(tm("LENGTH(\{ll1}) == 1024"))
          let lr_d = @kernel.assume_rule(tm("LENGTH(\{dd1}) == 128"))
          let rep_props = sd_fields(
            sd_apply(sd_instance("sd_scratch_replace_props", []), [info[0], lr_l, lr_d]),
          )
          let reassem = sd_apply(
            sd_instance("sd_token_tables_reassemble", []),
            [info[0], lr_l, lr_d],
          )
          let raw_fast_cells = sd_fast_raw_cells()
          let raw_fast = sd_bytes32(raw_fast_cells)
          let next_fast = sd_bytes32(sd_fast_next_cells())
          seq([
            @tactics.first_x_assum(u => {
              guard @logic.head_name(@kernel.concl(u)) == "st" else { return @tactics.no_tac }
              @tactics.strip_assume_tac(
                @equal.conv_rule(
                  sd_beta(),
                  @simp.pure_once_rewrite_rule(ths([thm("sd_ft_one")]))(
                    @equal.conv_rule(
                      sd_beta(),
                      @simp.pure_once_rewrite_rule(ths([thm("st")]))(u),
                    ),
                  ),
                ),
              )
            }),
            // Extract clean boundary from fgs[5]
            @logic.have(
              "sd_boundary((t : StreamDecState),(seed : \{bs}),sd_at(\{view},44),APPEND((base : \{bs}),(x : \{bs})),(out : \{bs}),out,(q0 : Num),Tokens(sd_at(\{view},16) == 1,(ll : \{sd_ns}),(dd : \{sd_ns}))) && sd_at(\{view},72) == 0 && sd_at(\{view},104) == 0",
              seq([
                @tactics.match_mp_tac(fgs[5]),
                arw([thm("sd_payload_cells"), @words.thm("VAL_WORD_0")]),
              ]),
            ),
            @logic.split_conjs(),
            // Apply sd_fast_point_step
            @tactics.mp_tac(
              sd_instance("sd_fast_point_step", [
                ("(view : \{bs})", view),
                ("(next : \{bs})", next_fast),
                ("(chunk : \{bs})", chunk),
                ("(buf : \{bs})", buf),
              ]),
            ),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                seq([
                  @tactics.repeat_tac(@tactics.conj_tac),
                  @tactics.first(
                    @list.List([
                      @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                      @logic.solve(
                        @tactics.first(
                          @list.List(
                            ([len, info[0], info[1], dst_foc[0], @equal.sym(inputs[3]), ranges[3], at12, opened] + fgs[:4].to_owned()).map(t =>
                              @tactics.accept_tac(t),
                            ),
                          ),
                        ),
                      ),
                      @logic.solve(arw([thm("sd_payload_cells"), @words.thm("VAL_WORD_0"), phase[0]])),
                      @logic.solve(
                        seq([
                          @tactics.disch_tac,
                          @tactics.match_mp_tac(thm("sd_fast_payload_image")),
                          @tactics.repeat_tac(@tactics.conj_tac),
                          @tactics.first(
                            @list.List([
                              @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                              @logic.solve(@tactics.accept_tac(info[0])),
                              @logic.solve(@tactics.accept_tac(info[1])),
                            ]),
                          ),
                        ]),
                      ),
                    ]),
                  ),
                ]),
                @tactics.disch_then(ex_step => {
                  seq([
                    @tactics.strip_assume_tac(ex_step),
                    // Prove sd_lower(sd_family(...), rank)(vs', lc', gs', ms', h')
                    rw([thm("sd_lower")]),
                    @tactics.thenl(
                      @tactics.conj_tac,
                      @list.List([
                        @tactics.first_assum(t => @tactics.accept_tac(t)),
                        seq([
                          sd_witness([sd_point_work(next_fast)]),
                          @tactics.thenl(
                            @tactics.conj_tac,
                            @list.List([
                              @tactics.first_assum(t => @tactics.accept_tac(t)),
                              seq([
                                rw([thm("sd_family")]),
                                seq(
                                  ([
                                    tm(raw_fast),
                                    tm("APPEND((x : \{bs}),(a : \{bs}))"),
                                    tm("APPEND((y : \{bs}),(dy : \{bs}))"),
                                    tm("(u : StreamDecState)"),
                                  ] + fast_locals).map(t => @tactics.exists_tac(t)),
                                ),
                                @tactics.thenl(
                                  @tactics.conj_tac,
                                  @list.List([
                                    seq([
                                      rw([thm("sd_payload_phase")]),
                                      @tactics.first_assum(t => @tactics.accept_tac(t)),
                                    ]),
                                    seq([
                                      // Rewrite st(NIL, regs_fast, sd_raw_mem(raw_fast, APPEND(y, dy)))
                                      @tactics.first_assum(len_r1 => {
                                        guard @basics.aconv(@kernel.concl(len_r1), tm("LENGTH((r1 : \{bs})) == 32768")) else { return @tactics.no_tac }
                                        let split_next = sd_split_payload(raw_fast_cells, [rep_props[0], len_r1])
                                        let splice_inst = sd_instance("sd_dst_splice", [
                                          ("(offw : Word[32])", word("off")),
                                          ("(capw : Word[32])", word("cap")),
                                        ])
                                        seq([
                                          @tactics.mp_tac(splice_inst),
                                          @tactics.thenl(
                                            @tactics.ants_tac,
                                            @list.List([
                                              seq([
                                                @tactics.repeat_tac(@tactics.conj_tac),
                                                @tactics.first(
                                                  @list.List([
                                                    @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                                                    @logic.solve(
                                                      seq([
                                                        @tactics.first_assum(t => {
                                                          guard @logic.head_name(@kernel.concl(t)) == "sd_point" && @logic.show(@kernel.concl(t)).contains(view) else { return @tactics.no_tac }
                                                          @tactics.assume_tac(sd_unfold("sd_point", t)[4])
                                                        }),
                                                        @tactics.mp_tac(inputs[2]),
                                                        @tactics.mp_tac(dst_bound),
                                                        @tactics.mp_tac(sd_unfold("sd_point", opened)[0]),
                                                        @int.asm_arith_tac,
                                                      ]),
                                                    ),
                                                    @logic.solve(
                                                      seq([
                                                        @tactics.assume_tac(sd_unfold("sd_point", opened)[0]),
                                                        @tactics.assume_tac(sd_unfold("sd_point", opened)[1]),
                                                        @tactics.assume_tac(sd_unfold("sd_point", opened)[2]),
                                                        @tactics.assume_tac(sd_unfold("sd_point", opened)[3]),
                                                        @tactics.assume_tac(sd_unfold("sd_point", opened)[4]),
                                                        @tactics.assume_tac(sd_unfold("sd_point", opened)[5]),
                                                        @tactics.assume_tac(sd_unfold("sd_point", opened)[6]),
                                                        @tactics.assume_tac(sd_unfold("sd_point", opened)[7]),
                                                        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_payload_cells")]))),
                                                        @int.asm_arith_tac,
                                                      ]),
                                                    ),
                                                    @logic.solve(
                                                      seq(inputs.map(u => @tactics.assume_tac(u)) + [@int.asm_arith_tac]),
                                                    ),
                                                    @logic.solve(
                                                      seq([
                                                        @tactics.first_assum(eq_b1 => {
                                                          guard @basics.is_eq(@kernel.concl(eq_b1)) && @basics.aconv(@equal.lhs(@kernel.concl(eq_b1)), tm("(b1 : \{bs})")) else { return @tactics.no_tac }
                                                          seq([
                                                            @tactics.assume_tac(sd_unfold("sd_point", opened)[4]),
                                                            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_payload_cells")]))),
                                                            @logic.have("val((c4 : Word[32])) == LENGTH((y : \{bs}))", @int.asm_arith_tac),
                                                            @logic.have("val((o1 : Word[32])) == LENGTH((y : \{bs}))+LENGTH((dy : \{bs}))", @int.asm_arith_tac),
                                                            @tactics.pop_assum(eq_o1 => {
                                                              @tactics.pop_assum(eq_c4 => {
                                                                rw([eq_b1, eq_c4, eq_o1])
                                                              })
                                                            }),
                                                          ])
                                                        }),
                                                      ]),
                                                    ),
                                                  ]),
                                                ),
                                              ]),
                                              @tactics.disch_then(spl => {
                                                let after_fast = [
                                                    split_next,
                                                    reassem,
                                                    input[1],
                                                    @equal.sym(spl),
                                                  ] + heap_defs
                                                seq([
                                                  g_st => {
                                                    let goal_h = parts(g_st.1)[7]
                                                    @tactics.first_assum(h_star => {
                                                      guard @logic.head_name(@kernel.concl(h_star)) == "star" && @basics.aconv(parts(@kernel.concl(h_star))[2], goal_h) else { return @tactics.no_tac }
                                                      let h2 = @simp.rewrite_rule(ths(after_fast))(@equal.conv_rule(sd_beta(), h_star))
                                                      seq(sd_flat(h2).map(u => @tactics.assume_tac(u)))
                                                    })(g_st)
                                                  },
                                                  rw([thm("st")]),
                                                  @tactics.conv_tac(sd_beta()),
                                                  rw(after_fast),
                                                  @tactics.repeat_tac(@tactics.conj_tac),
                                                  @tactics.first_assum(t => @tactics.accept_tac(t)),
                                                ])
                                              }),
                                            ]),
                                          ),
                                        ])
                                      }),
                                    ]),
                                  ]),
                                ),
                              ]),
                            ]),
                          ),
                        ]),
                      ]),
                    ),
                  ])
                }),
              ]),
            ),
          ])(g)
        }
        let selected = sd_under(
          claim,
          [],
          seq([
            @simp.pure_once_rewrite_tac(ths([thm("sd_entails")])),
            gen,
            @tactics.disch_then(t => {
              let old_h = @simp.rewrite_rule(ths(before))(t)
              seq(sd_flat(old_h).map(u => @tactics.assume_tac(u)))
            }),
            rw([thm(name)]),
            witnesses,
            @logic.beta_goal(),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                // 3 entailment obligations: dead->ret, post_target->post, jump_target->jump
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    // sd_entails(dead, ret)
                    rw([thm("sd_entails")]),
                    @tactics.thenl(
                      @tactics.conj_tac,
                      @list.List([
                        // sd_entails(post_target, post)
                        seq([
                          @simp.pure_once_rewrite_tac(ths([thm("sd_entails")])),
                          gen,
                          @tactics.conv_tac(@equal.land_conv(sd_beta())),
                          @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
                          slow_tac(true),
                        ]),
                        // sd_entails(jump_target, jump)
                        seq([
                          @simp.pure_once_rewrite_tac(ths([thm("sd_entails")])),
                          gen,
                          @tactics.conv_tac(@equal.land_conv(sd_beta())),
                          @tactics.thenl(
                            @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
                            @list.List([
                              fast_tac,
                              slow_tac(false),
                            ]),
                          ),
                        ]),
                      ]),
                    ),
                  ]),
                ),
                // guard_ && pre_state
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    seq([
                      rw([thm("wasm_bool_zero")]),
                      rw(phase),
                      rw([@equal.gsym(@words.thm("VAL_EQ"))]),
                      @tactics.conv_tac(@words.word_reduce_conv),
                      rw(phase),
                      @int.arith_tac,
                    ]),
                    seq([
                      rw(before),
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.first(
                        @list.List([
                          @logic.solve(@tactics.accept_tac(ft_guard_ok)),
                          @logic.solve(
                            @tactics.first_assum(t => @tactics.accept_tac(t)),
                          ),
                          @logic.solve(
                            seq([
                              @tactics.conv_tac(@words.word_reduce_conv),
                              rw([@equal.gsym(@words.thm("VAL_EQ"))]),
                              @tactics.conv_tac(@words.word_reduce_conv),
                              g => @tactics.accept_tac(sd_arithmetic(nums, g.1))(g),
                            ]),
                          ),
                        ]),
                      ),
                    ]),
                  ]),
                ),
              ]),
            ),
          ]),
        )
        sd_dispatch_path(target, selected, 8)
      })
    },
  )
  @bool.disch(guard_, result)
}

// The same suffix handles every failed input request. The live phase
// survives until report on a non-final slice. On a final slice, reject
// only the actual truncated prefix, without claiming suffix stability.

///|
fn sd_cover_suffix() -> Unit raise {
  let xs = sd_xs
  let ph = word("r10")
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let chunk = "take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))"
  let wait = normal(
    @kernel.inst_rule(
      @list.List([
        (tm(ph), tm(word("phase"))),
        (tm(word("word(1)")), tm(word("status"))),
        (tm(values(sd_dispatch_regs())), tm("(locals : List[Value])")),
      ]),
      @bool.spec_all(thm("sd_return_wait")),
    ),
  )
  let fail = normal(
    @kernel.inst_rule(
      @list.List([
        (tm(ph), tm(word("phase"))),
        (tm(values(sd_dispatch_regs())), tm("(locals : List[Value])")),
      ]),
      @bool.spec_all(thm("sd_return_truncated")),
    ),
  )
  let (pre, exit) = @basics.dest_imp(@kernel.concl(wait))
  let ret = parts(exit)[1]
  let facts = @basics.conjuncts(pre).to_array()[:6].to_owned()
  let point = facts[0]
  facts.push(tm(sd_room_check))
  facts.push(tm("LENGTH(\{x}) == val(\{word("n")})"))
  facts.push(tm("val(\{word("eof")}) == 1 → dec_reject((t : StreamDecState),NIL)"))
  let suffix = @basics.list_mk_icomb("sd_suffix_cases", @list.List([ret, ret]))
  let frame = sd_raw_cells(xs, y)
  let image = (cells : Array[String]) => {
    region(cells).replace_all(
      old="(fp : \{rty})",
      new="(" + sd_raw_frame + ")",
    )
  }
  let keep = tm(image(frame[1:].to_owned()))
  let mem = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{sd_room_check}) && (\{image(frame)})(gs,ms,h)"
  let before = sd_exp_view(sd_dispatch_regs(), [], mem)
  let rule = thm("sd_case_starved")
  let pred = @basics.strip_abs(
      @equal.rhs(@basics.strip_forall(@kernel.concl(rule)).1),
    ).1
  let vars = @basics.strip_exists(pred).0.to_array()
  let witnesses = vars.map(x => if x == tm("(fp : \{rty})") { keep } else { x })
  let entail = @basics.list_mk_icomb("sd_entails", @list.List([before, suffix]))
  let claim = @bool.mk_imp(@bool.list_mk_conj(@list.List(facts)), entail)
  let data = sd_fields(
    @simp.pure_once_rewrite_rule(ths([thm("sd_point")]))(
      @kernel.assume_rule(point),
    ),
  )
  let ready = @tactics.first_assum(u => @tactics.accept_tac(u))
  let flag = "\{word(sd_cell_value("20"))} == word(0)"
  let branch_ = (last : Bool) => {
    let need = if last { "!(" + flag + ")" } else { flag }
    seq([
      @logic.have(
        need,
        seq([
          rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
          @tactics.conv_tac(@words.word_reduce_conv),
          @tactics.mp_tac(data[2]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.pop_assum(u => rw([u])),
      @tactics.match_mp_tac(if last { fail } else { wait }),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(ready)),
      @tactics.try_tac(
        @logic.solve(
          seq([@tactics.first_assum(u => @tactics.match_mp_tac(u)), ready]),
        ),
      ),
      arw([@words.word_reduce_conv(tm("val(\{word("word(1)")})"))]),
    ])
  }
  let _ = @logic.lemma_term(
    "sd_cover_suffix",
    @bool.list_mk_forall(@kernel.frees(claim), claim),
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_write_other32", [xs, "12", ph, "20"], @int.asm_arith_tac),
      @logic.have(
        "\{x} == \{chunk}",
        seq([
          @tactics.mp_tac(data[6]),
          @tactics.mp_tac(at("store_slice", [chunk, "(NIL : \{bs})"])),
          rw([@lists.thm("APPEND_NIL")]),
          @tactics.first_assum(u => {
            if @basics.aconv(
              @kernel.concl(u),
              tm("LENGTH(\{x}) == val(\{word("n")})"),
            ) {
              @tactics.mp_tac(u)
            } else {
              @tactics.no_tac
            }
          }),
          @tactics.first_assum(u => {
            if @basics.aconv(
              @kernel.concl(u),
              tm("val(\{word("n")}) == LENGTH(\{chunk})"),
            ) {
              @tactics.mp_tac(u)
            } else {
              @tactics.no_tac
            }
          }),
          @tactics.disch_then(u1 => {
            @tactics.disch_then(u2 => {
              @tactics.disch_then(u3 => {
                @tactics.disch_then(u4 => {
                  let len_eq = @kernel.trans(u2, u1)
                  let x_eq = @equal.subs(ths([len_eq]), u4)
                  @tactics.accept_tac(@kernel.trans(x_eq, @bool.conjunct1(u3)))
                })
              })
            })
          }),
        ]),
      ),
      @simp.pure_once_rewrite_tac(ths([thm("sd_entails")])),
      gen,
      @tactics.disch_tac,
      rw([thm("sd_suffix_cases"), rule]),
      seq(witnesses.map(v => @tactics.exists_tac(v))),
      @logic.beta_goal(),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              rw([thm("sd_entails")]),
              @tactics.thenl(
                @class.asm_cases_tac(tm("val(\{word("eof")}) == 1")),
                @list.List([branch_(true), branch_(false)]),
              ),
            ]),
          ),
          ready,
        ]),
      ),
    ]),
    kind="theorem",
  )
}

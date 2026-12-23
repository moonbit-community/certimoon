// Discharge the two call premises of se_call_adequacy. On a rejection
// the frame can contain the entire state payload and every other buffer.
// Only the words inspected by the native must be exposed as cells.

///|
let caller_vars : String = "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, " +
  "∀ memidx : Num, ∀ outside : \{heap}, ∀ vs0 : List[Value], ∀ rest : \{regions}, "

///|
let caller_ok = "se_natives(inst,fs) && s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(memidx) && memidx < LENGTH(s_mems(s)) && globs_ok(s,f)"

///|
let caller_mem = "EL((memidx : Num),s_mems((s : Wstore)))"

///|
let len_region = "(val(word_sub((p : Word[32]),word(4))),serialise_i32((len : Word[32])))"

///|
fn return_regions(rc : String, rs : String) -> String {
  "(rc : Word[32]) => (after : \{regions}) => rc == (\{rc}) && after == \{rs}"
}

///|
fn whole_statement(
  index : Int32,
  params : Array[String],
  vars : Array[String],
  check : String,
  rc : String,
  rs : String,
  out : String,
  budget : String,
) -> String {
  let actual = values(params)
  let result = return_regions(rc, out)
  caller_vars +
  vars.map(v => "∀ \{v}, ").join("") +
  "\{caller_ok} && (\{check}) && region_image(\{rs},outside,\{caller_mem}) → " +
  "se_execution(\{index},fs,inst,s,f,memidx,outside,vs0,\{actual},\{result},\{budget})"
}

///|
fn image_rules() -> Unit raise {
  let exact = "(x : \{heap}) => x == outside"
  let _ = lemma(
    "se_image_cells",
    "∀ rs : \{regions}, ∀ outside : \{heap}, ∀ h : \{heap}, " +
    "se_image(rs,outside,h) == region_cells(rs,\{exact},h)",
    rw([thm("se_image"), thm("region_reconstruct")]),
  )
}

///|
fn cell_regions(cells : Array[String]) -> String {
  cells.rev_fold(init="(rest : " + regions + ")", (acc, p) => {
    "CONS(" + p[3:].to_owned() + "," + acc + ")"
  })
}

///|
fn whole_call(
  ctx : Calls,
  entry : Contract,
  framing? : Framing,
  idle? : FirstExit,
) -> Unit raise {
  let f = as_export(entry)
  let params = if idle is Some(i) {
    i.params()
  } else if framing is Some(s) {
    s.params()
  } else if f.index == 25 {
    init_regs
  } else {
    step_regs
  }
  let short = f.name.has_suffix("_short")
  let step = f.name == "step_reject"
  let result = if idle is Some(i) {
    i.reply()
  } else if framing is Some(_) {
    z
  } else if short {
    "word(4294967288)"
  } else if step {
    word("errcode")
  } else {
    err_word
  }
  let req = if idle is Some(i) {
    i.requires(ms="mem_length(" + caller_mem + ")")
  } else if framing is Some(s) {
    s.requires(ms="mem_length(" + caller_mem + ")")
  } else if short {
    minimum
  } else if step {
    held(0)
  } else {
    rejected
  }
  let region_list = if idle is Some(i) {
    cell_regions(i.cells(false))
  } else if framing is Some(s) {
    cell_regions(s.dirty())
  } else if step {
    validation_regions()
  } else {
    "CONS(\{len_region},(rest : \{regions}))"
  }
  let args = values(params)
  let out = if idle is Some(i) {
    cell_regions(i.cells(true))
  } else if framing is Some(s) {
    cell_regions(s.completed())
  } else {
    region_list
  }
  let budget = if idle is Some(i) && i.fill is Some(_) {
    "1000000000000000"
  } else if idle is Some(i) && i.pending {
    "13000000000"
  } else if framing is Some(_) {
    "1000000000000000"
  } else {
    "10000"
  }
  let rs = return_regions(result, out)
  let env = ["(fs : List[Cl])", "s_tabs((s : Wstore))", inst]
  let base = "(vs0 : List[Value])"
  let locs = "f_locs((f : Wframe))"
  let exact = "(x : \{heap}) => x == (outside : \{heap})"
  let more = "region_cells((rest : \{regions}),\{exact})"
  let fr = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "(gs == gvals((s : Wstore),(f : Wframe)) && ms == mem_length(\{caller_mem})) && \{more}(h)"
  let binders = f.vars[:f.vars.length() - 1].to_owned()
  let actuals = binders.map(v => "(\{v})") + [fr]
  let call = env + actuals + [base, locs]
  let bound = at("se_" + f.name + "_call_term", call)
  let spec = @bool.ispecl(
    @list.List(([inst] + actuals).map(tm)),
    ctx.specs[f.name],
  )
  let table = at("se_module_specs", env)
  let b = @bool.undisch(bound)
  let cost = parts(@kernel.concl(b))
  let limit = @bool.ispecl(
    @list.List(cost + [tm(budget)]),
    thm("enc_term_mono"),
  )
  let bound_tac = if f.name == "step_fill_gzip" {
    seq([
      @tactics.mp_tac(@bool.ispec(tm(word("n")), @words.thm("VAL_BOUND"))),
      rw([@words.thm("DIMINDEX_32")]),
      @int.arith_tac,
    ])
  } else {
    @int.arith_tac
  }
  let le = @tactics.prove(@basics.dest_imp(@kernel.concl(limit)).0, bound_tac)
  let term = @bool.mp(@bool.mp(limit, le), b)
  let adequacy = at("se_call_adequacy", [
    f.index.to_string(),
    env[0],
    inst,
    "(s : Wstore)",
    "(f : Wframe)",
    "(memidx : Num)",
    "(outside : " + heap + ")",
    base,
    args,
    region_list,
    rs,
    budget,
  ])
  let q = parts(@kernel.concl(spec))[3]
  let post = tm(
    @logic.call_post("(" + @term_syntax.print_term(q) + ")", base, locs),
  )
  let unfold = ["se_image_cells", "region_cons", "star_pure_r"].map(thm) +
    [
      @equal.gsym(thm("star_assoc")),
      @class.thm("ETA_AX"),
      @pair.thm("FST"),
      @pair.thm("SND"),
    ]
  let before = seq([
    rw([thm("se_before")] + unfold),
    strip,
    @tactics.exists_tac(tm(args)),
    arw([]),
    @int.asm_arith_tac,
  ])
  let after = seq([
    rw([thm("se_after")] + unfold),
    strip,
    arw([]),
    @tactics.exists_tac(tm(word(result))),
    @tactics.exists_tac(tm(out)),
    arw(unfold),
  ])
  let safe = seq([
    @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
    @tactics.exists_tac(tm("se_spec(" + inst + ")")),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        seq([@tactics.match_mp_tac(table), arw([])]),
        seq([
          @tactics.match_mp_tac(thm("sl_conseq_g")),
          @tactics.exists_tac(cost[3]),
          @tactics.exists_tac(post),
          @tactics.exists_tac(tm("(NIL : List[" + @logic.sassn + "])")),
          @tactics.thenl(
            @tactics.repeat_tac(@tactics.conj_tac),
            @list.List([
              before,
              seq([
                @tactics.match_mp_tac(thm("sl_call_g")),
                @tactics.accept_tac(spec),
              ]),
              after,
              @tactics.refl_tac,
              seq([rw([@lists.thm("LENGTH")]), strip, @int.asm_arith_tac]),
            ]),
          ),
        ]),
      ]),
    ),
  ])
  let termination = seq([
    @tactics.match_mp_tac(thm("sl_term_pre")),
    @tactics.exists_tac(cost[3]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([before, @tactics.accept_tac(term)]),
    ),
  ])
  let goal = whole_statement(
    f.index,
    params,
    binders,
    req,
    result,
    region_list,
    out,
    budget,
  )
  let _ = lemma(
    "se_" + f.name + "_total",
    goal,
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.conv_tac(@simp.rewr_conv(thm("se_execution"))),
      @tactics.match_mp_tac(adequacy),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          safe,
          seq([
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([termination, arw([])]),
            ),
          ]),
        ]),
      ),
      @logic.show_goal("closed call"),
    ]),
    kind="theorem",
  )
}

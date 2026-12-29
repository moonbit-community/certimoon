// Quantify the frame after the read. Only a completed extra field
// determines how many old width bytes the expansion helper borrows.

///|
fn sd_rle_cl_bytes() -> String {
  "take(230,drop(640,(view : \{bs})))"
}

///|
fn sd_rle_call_env() -> Array[(String, String)] {
  sd_header_env() + [(sd_cl_rows, sd_rle_cl_bytes())]
}

///|
fn sd_rle_frame_vars() -> Array[String] {
  [
    sd_prior,
    sd_old_run,
    sd_padding,
    sd_ll,
    sd_dd,
    sd_lwidth,
    sd_dwidth,
    "(fp : \{rty})",
  ]
}

///|
fn sd_rle_paths(phase : Int32) -> Array[String] {
  if phase == 7 {
    ["bad", "code", "extra", "run"]
  } else {
    ["extra", "run"]
  }
}

///|
fn sd_rle_read_vars(path : String) -> Array[String] {
  ["u", "r", "w"].map(word) +
  (match path {
    "code" => [word("a"), word("g")]
    "extra" => [word("a"), word("g"), word("sym")]
    "run" => [word("sym"), word("extra")]
    _ => []
  })
}

///|
fn sd_rle_run_vars() -> Array[String] {
  [
    "(seed : \{bs})",
    "(base : \{bs})",
    "(out : \{bs})",
    "(p : Num)",
    "(q : Num)",
    "(a : Num)",
    "(b : Num)",
    "(k : Num)",
    "(lens : \{sd_ns})",
  ]
}

///|
fn sd_rle_event(phase : Int32, path : String) -> @kernel.Term raise {
  let run = path == "run"
  let result = if run {
    sd_rle_entry("sym", "extra")
  } else {
    sd_rle_plain(path)
  }
  let env = @list.List(sd_rle_call_env().map(p => (tm(p.1), tm(p.0))))
  let eq = @kernel.vsubst(env, tm("\{sd_hdr_output(phase)} == \{result}"))
  let forall = @bool.list_mk_forall(@list.List(sd_rle_frame_vars().map(tm)), eq)
  let progress = if run {
    @bool.list_mk_exists(
      @list.List(sd_rle_run_vars().map(tm)),
      tm("\{sd_rle_history()} && \{sd_rle_read_run()}"),
    )
  } else {
    @basics.dest_imp(@kernel.concl(sd_instance("sd_rle_pause_" + path, []))).1
  }
  let claim = @bool.mk_conj(forall, progress)
  @bool.list_mk_exists(@list.List(sd_rle_read_vars(path).map(tm)), claim)
}

///|
fn sd_rle_emit(
  phase : Int32,
  path : String,
  actual : @kernel.Thm,
  read : Array[@kernel.Thm],
  params : Array[(String, String)],
) -> @kernel.Thm raise {
  let paths = sd_rle_paths(phase)
  let goals = paths.map(tag => sd_rle_event(phase, tag))
  let j = if path == "run" {
    paths.length() - 1
  } else if path == "extra" {
    paths.length() - 2
  } else if path == "code" {
    1
  } else {
    0
  }
  let env = @list.List(params.map(p => (tm(p.1), tm(p.0))))
  let witnesses = sd_rle_read_vars(path).map(t => @kernel.vsubst(env, tm(t)))
  let eq = @bool.genl(@list.List(sd_rle_frame_vars().map(tm)), actual)
  let nums = sd_numbers(read)
  let solve = (g : @kernel.Term) => {
    sd_under(
      g,
      nums,
      seq([
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
        rw(
          [
            thm("sd_cell_val"),
            @words.thm("WORD_VAL"),
            @words.thm("VAL_WORD_0"),
            @arith.thm("ADD_CLAUSES"),
            thm("le_bits"),
          ] +
          read.filter(t => @basics.is_eq(@kernel.concl(t))),
        ),
        @int.asm_arith_tac,
      ]),
    )
  }
  let done = if path == "run" {
    let pre = @kernel.vsubst(
      env,
      tm("\{sd_rle_history()} && \{sd_rle_read_run()}"),
    )
    let used = sd_rle_run_vars().map(t => @kernel.vsubst(env, tm(t)))
    let statement = @kernel.vsubst(
      env,
      @bool.list_mk_exists(
        @list.List(sd_rle_run_vars().map(tm)),
        tm("\{sd_rle_history()} && \{sd_rle_read_run()}"),
      ),
    )
    sd_under(
      statement,
      [],
      seq([
        seq(used.map(t => @tactics.exists_tac(t))),
        @tactics.accept_tac(sd_fill(pre, read, solve)),
      ]),
    )
  } else {
    sd_apply(sd_instance("sd_rle_pause_" + path, params), read, solve~)
  }
  let proof = sd_under(
    goals[j],
    [],
    seq([
      seq(witnesses.map(t => @tactics.exists_tac(t))),
      @tactics.accept_tac(@bool.conj(eq, done)),
    ]),
  )
  sd_run_pick(goals, j, proof)
}

///|
fn sd_rle_prior() -> String {
  "APPEND((base : \{bs}),(x : \{bs}))"
}

///|
fn sd_rle_env() -> Array[(String, String)] {
  [
    (sd_state, "(view : \{bs})"),
    ("(c : \{bs})", sd_rle_prior()),
    ("(q : Num)", "dec_bits((t : StreamDecState))"),
  ]
}

///|
fn sd_rle_start(
  phase : Int32,
  facts : Array[@kernel.Thm],
  next : (Array[@kernel.Thm]) -> @kernel.Thm raise,
) -> @kernel.Thm raise {
  let s = "(view : \{bs})"
  let rule = sd_apply(sd_instance("sd_header_stage_7", sd_rle_env()), facts)
  let header = facts.filter(t => {
      @logic.head_name(@kernel.concl(t)) == "sd_header_prefix"
    })[0]
  let stages = sd_flat(@kernel.eq_mp(rule, header))
  let rle = sd_unfold("sd_rle_prefix", stages.last().unwrap())
  let run = sd_unfold(
    "sd_running",
    facts.filter(t => @logic.head_name(@kernel.concl(t)) == "sd_running")[0],
  )
  let bounds = sd_unfold("sd_private", run[3])
  let branch_ = @simp.rewrite_rule(ths([]))(
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      @simp.rewrite_rule(ths([stages[0]]))(run[4]),
    ),
  )
  let before = facts + stages + rle[:3].to_owned() + bounds + sd_fields(branch_)
  let size = sd_arithmetic(bounds, tm("\{sd_rle_at(76)} < 15"))
  let chosen = sd_recover(rle[3], body => {
    let raw = sd_fields(body)
    let choice = @simp.rewrite_rule(ths([facts[4]]))(raw[4])
    let data = before + raw[:4].to_owned()
    let p = "(a : Num)"
    let replay = @bool.mp(
      at("sd_runs_replay", [
        "(k : Num)",
        sd_rle_prior(),
        "(NIL : \{bs})",
        sd_header_begin(7),
        sd_header_tree(s, sd_rle_prior()),
        sd_rle_target(),
        p,
        "(lens : \{sd_ns})",
      ]),
      raw[0],
    )
    let start = data + [@bool.conjunct1(replay)]
    if phase == 7 {
      return next(start + [choice] + sd_unfold("sd_code_prefix", choice))
    }
    sd_recover(choice, witness => {
      let fields = sd_fields(witness)
      let flag = sd_fields(branch_).last().unwrap()
      let v = sd_rle_at(104)
      let condition = sd_arithmetic(
        [flag, facts[4]],
        tm(
          "16 <= \{v} && \{v} < 19 && (\{v} == 16 → !(\{sd_rle_at(100)} == 0))",
        ),
      )
      let k = sd_under(
        tm(
          "(if \{v} == 16 { 2 } else if \{v} == 17 { 3 } else { 7 }) == sd_repeat_bits(\{v})",
        ),
        [@bool.conjunct1(condition)],
        seq([
          rw([thm("sd_repeat_bits")]),
          @tactics.repeat_tac(@class.cond_cases_tac),
          @int.asm_arith_tac,
        ]),
      )
      let field = @equal.subs(ths([k]), fields[2])
      let decoded = sd_apply(
        at("sd_symbol_extension", [
          sd_rle_prior(),
          "(NIL : \{bs})",
          p,
          sd_header_tree(s, sd_rle_prior()),
          "7",
          v,
          "(b : Num)",
        ]),
        fields,
      )
      next(
        start +
        fields +
        [@bool.conjunct1(decoded)] +
        sd_fields(condition) +
        [field] +
        sd_unfold("sd_field_prefix", field),
      )
    })
  })
  @bool.conj(size, chosen)
}

///|
let sd_env : String = "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, " +
  "∀ j : Num, ∀ outside : \{heap}, ∀ vs0 : List[Value], ∀ rest : \{regions}, "

///|
let sd_established = "sd_natives(inst,fs) && s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s,f)"

///|
let sd_memory = "EL((j : Num),s_mems((s : Wstore)))"

///|
let sd_no_calls = "((a : Num) => (P : \{@logic.fprop}) => (Q : \{@logic.fprop}) => false)"

///|
let sd_heap_frame : String = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
  "(gs == gvals((s : Wstore),(f : Wframe)) && ms == mem_length(\{sd_memory})) && " +
  "region_cells((rest : \{regions}),(x : \{heap}) => x == (outside : \{heap}),h)"

///|
fn sd_cells(parts : Array[String]) -> String {
  parts.rev_fold(init="(rest : " + regions + ")", (acc, x) => {
    "CONS(" + x[3:].to_owned() + "," + acc + ")"
  })
}

///|
fn sd_whole(short : Bool) -> Unit raise {
  let p = "(p : Word[32])"
  let f = "(format : Word[32])"
  let len = "(len : Word[32])"
  let h = "(header : \{bs})"
  let arg = "sd_init(\{len},\{f},\{h})"
  let index = if short { "11" } else { "12" }
  let ret = if short { "word(4294967288)" } else { "FST(\{arg})" }
  let before = if short { [sd_len] } else { ["pts(val(\{p}),\{h})", sd_len] }
  let after = if short {
    before
  } else {
    ["pts(val(\{p}),SND(\{arg}))", sd_len]
  }
  let input = sd_cells(before)
  let output = sd_cells(after)
  let result = "(rc : Word[32]) => (rs : \{regions}) => rc == \{ret} && rs == \{output}"
  let env = ["(fs : List[Cl])", "s_tabs((s : Wstore))", inst]
  if !short {
    let _ = lemma(
      "sd_empty_specs",
      mod_vars + "∀ n : Num, specs_ok(n,\{sd_no_calls},fs,tabs,inst)",
      rw([thm("specs_ok")]),
    )
    let _ = lemma(
      "sd_image_cells",
      "∀ rs : \{regions}, ∀ outside : \{heap}, ∀ h : \{heap}, " +
      "sd_image(rs,outside,h) == region_cells(rs,(x : \{heap}) => x == outside,h)",
      rw([thm("sd_image"), thm("region_reconstruct")]),
    )
  }
  let specs = at("sd_empty_specs", env)
  let image = thm("sd_image_cells")
  let regs = if short { sd_regs } else { sd_args }
  let typed = regs.map(x => "(\{x} : Word[32])")
  let total = if short {
    let body = at(
      "sd_step_short_native",
      [sd_no_calls] +
      env +
      typed.filter(x => x != "(table : Word[32])") +
      [len, sd_heap_frame, "(args : List[Value])"],
    )
    @bool.undisch(@bool.mp(body, specs))
  } else {
    let native = at(
      "sd_init_native",
      [sd_no_calls] +
      env +
      [p, f, len, h, sd_heap_frame, "(args : List[Value])"],
    )
    @logic.total_g(native, @logic.term_of_bound(specs, native))
  }
  let body = @bool.gen(tm("(args : List[Value])"), total)
  let cost = @kernel.rand(@kernel.concl(total))
  let vars = [sd_no_calls] + env + typed
  let guard_cond = if short {
    sd_short
  } else {
    sd_check
    .replace_all(old="val(len)", new="val(\{len})")
    .replace_all(old="LENGTH(header)", new="LENGTH(\{h})")
    .replace_all(old="val(p)", new="val(\{p})")
  }
  let fp = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    guard_cond +
    " && (\{region(before)})(gs,ms,h)"
  let qp = sd_fpre + "args == \{values([ret])} && (\{region(after)})(gs,ms,h)"
  let subst = (a : String) => {
    @kernel.vsubst(
      @list.List([(tm(sd_heap_frame), tm("(fp : \{rty})"))]),
      tm(a),
    )
  }
  let forward = normal(
    @bool.ispecl(
      @list.List(vars.map(tm) + [subst(fp), subst(qp), cost]),
      thm(if short { "sd_step_forward_total" } else { "sd_init_forward_total" }),
    ),
  )
  let need = sd_fields(
    @kernel.assume_rule(@basics.dest_imp(@kernel.concl(forward)).0),
  )
  let arity = @tactics.prove(@kernel.concl(need[2]), arity_tac())
  let load = sd_accept(forward, [
    specs,
    @kernel.assume_rule(@kernel.concl(need[1])),
    arity,
    normal(body),
  ])
  let call = sd_spec_at(load, [
    @logic.sa_false,
    "(NIL : List[\{@logic.sassn}])",
    "(vs0 : List[Value])",
    "f_locs((f : Wframe))",
  ])
  let (safe, term) = @bool.conj_pair(
    @simp.pure_rewrite_rule(ths([thm("sl_total_g")]))(call),
  )
  let fields = parts(@kernel.concl(safe))
  let budget = @term_syntax.print_term(@kernel.rand(@kernel.concl(term)))
  let args = values(regs)
  let rule = at("sd_call_adequacy", [
    index,
    env[0],
    inst,
    "(s : Wstore)",
    "(f : Wframe)",
    "(j : Num)",
    "(outside : \{heap})",
    "(vs0 : List[Value])",
    args,
    input,
    result,
    budget,
  ])
  let unfold = [
    image,
    thm("region_cons"),
    thm("star_pure_r"),
    @equal.gsym(thm("star_assoc")),
    @class.thm("ETA_AX"),
    @pair.thm("FST"),
    @pair.thm("SND"),
  ]
  let pre = seq([
    rw([thm("sd_before")] + unfold),
    strip,
    @tactics.exists_tac(tm(args)),
    arw([]),
    @logic.show_goal("init pre"),
  ])
  let post = seq([
    rw([thm("sd_after")] + unfold),
    strip,
    arw([]),
    @tactics.exists_tac(tm("(\{ret} : Word[32])")),
    @tactics.exists_tac(tm(output)),
    arw(unfold),
    @logic.show_goal("init post"),
  ])
  let safety = seq([
    @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
    @tactics.exists_tac(tm(sd_no_calls)),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @tactics.accept_tac(specs),
        seq([
          @tactics.match_mp_tac(thm("sl_conseq_g")),
          @tactics.exists_tac(fields[5]),
          @tactics.exists_tac(fields[7]),
          @tactics.exists_tac(fields[8]),
          @tactics.thenl(
            @tactics.repeat_tac(@tactics.conj_tac),
            @list.List([
              pre,
              @tactics.accept_tac(safe),
              post,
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
    @tactics.exists_tac(fields[5]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([pre, @tactics.accept_tac(term)]),
    ),
  ])
  let prefix = if short {
    sd_registers + "∀ len : Word[32], "
  } else {
    "∀ p : Word[32], ∀ format : Word[32], ∀ len : Word[32], ∀ header : \{bs}, "
  }
  let goal = sd_env +
    prefix +
    "\{sd_established} && \{guard_cond} && region_image(\{input},outside,\{sd_memory}) → " +
    "sd_execution(\{index},fs,inst,s,f,j,outside,vs0,\{args},\{result},\{budget})"
  let name = if short { "sd_step_short_total" } else { "inflate_init_total" }
  let _ = lemma(
    name,
    goal,
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.conv_tac(@simp.rewr_conv(thm("sd_execution"))),
      @tactics.match_mp_tac(rule),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          safety,
          @tactics.thenl(@tactics.conj_tac, @list.List([termination, arw([])])),
        ]),
      ),
    ]),
    kind="theorem",
    doc=if short {
      "A short state returns -8 before any other operand is dereferenced. All memory is unchanged."
    } else {
      "Whole-memory initialization with an arbitrary outside heap. The length cell and all bytes outside the 256-byte header are preserved."
    },
  )
}

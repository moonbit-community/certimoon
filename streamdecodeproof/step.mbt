// The module entry forwards ten of the eleven operands. The reserved
// CRC table is owned by the frame. Keep the native-body premise explicit
// so a proof of the forwarding stub cannot certify an unproved decoder.

///|
let sd_regs : Array[String] = [
  "p", "src", "i", "n", "dst", "off", "cap", "dict", "has", "table", "eof",
]

///|
let sd_rel = "(Word[32],\{regions}) -> Bool"

///|
let sd_context : String = "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, " +
  "∀ j : Num, ∀ outside : \{heap}, ∀ vs0 : List[Value], "

///|
let sd_registers : String = sd_regs.map(x => "∀ \{x} : Word[32], ").join("")

///|
fn step_adequacy() -> Unit raise {
  let view = "gs == gvals((s : Wstore),(f : Wframe)) && ms == mem_length(\{sd_memory})"
  let fp = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    view +
    " && sd_image((initial : \{regions}),(outside : \{heap}),h)"
  let qp = sd_fpre +
    view +
    " && (∃ status : Word[32], ∃ output_rs : \{regions}, " +
    "args == [V_num(ConstInt32(status))] && (result : \{sd_rel})(status,output_rs) && " +
    "sd_image(output_rs,(outside : \{heap}),h))"
  let g = "(G : \{@logic.specs_ty})"
  let b = "(b : Num)"
  let fs = "(fs : List[Cl])"
  let regs = sd_regs.map(x => "(" + x + " : Word[32])")
  let args = values(sd_regs)
  let forward = normal(
    at(
      "sd_step_forward_total",
      [g, fs, "s_tabs((s : Wstore))", inst] + regs + [fp, qp, b],
    ),
  )
  let need = sd_fields(
    @kernel.assume_rule(@basics.dest_imp(@kernel.concl(forward)).0),
  )
  let arity = @tactics.prove(
    @kernel.concl(need[2]),
    seq([strip, arw([@lists.thm("LENGTH")])]),
  )
  let prems = need.map(t => @kernel.assume_rule(@kernel.concl(t)))
  let load = sd_accept(forward, [prems[0], prems[1], arity, prems[3]])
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
  let budget = "4+(10+(4+b))"
  let rule = at("sd_call_adequacy", [
    "11",
    fs,
    inst,
    "(s : Wstore)",
    "(f : Wframe)",
    "(j : Num)",
    "(outside : \{heap})",
    "(vs0 : List[Value])",
    args,
    "(initial : \{regions})",
    "(result : \{sd_rel})",
    "4+(10+(4+\{b}))",
  ])
  let pre = seq([
    rw([thm("sd_before")]),
    strip,
    @tactics.exists_tac(tm(args)),
    arw([]),
  ])
  let post = seq([
    rw([thm("sd_after")]),
    strip,
    arw([]),
    sd_witness(["(status : Word[32])", "(output_rs : \{regions})"]),
    arw([]),
  ])
  let safety = seq([
    @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
    @tactics.exists_tac(tm(g)),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @tactics.accept_tac(prems[0]),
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
  let spec = @term_syntax.print_term(@kernel.concl(prems[0]))
  let body = @term_syntax.print_term(@kernel.concl(prems[3]))
  let goal = sd_context +
    sd_registers +
    "∀ initial : \{regions}, ∀ result : \{sd_rel}, ∀ G : \{@logic.specs_ty}, ∀ b : Num, " +
    "(\{spec}) && (\{body}) && \{sd_established} && region_image(initial,outside,\{sd_memory}) → " +
    "sd_execution(11,fs,inst,s,f,j,outside,vs0,\{args},result,\{budget})"
  let _ = lemma(
    "sd_step_from_native",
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
    doc="For every whole-memory postcondition, a total native-body proof and validated callees suffice for the exact eleven-operand call. Forwarding and invocation add eighteen reductions.",
  )
}

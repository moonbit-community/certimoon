// Keep the two halves of a stored header separate. Mode 31 below
// denotes the second field in phase 3 and is never a machine phase.

///|
fn sd_header_phase(mode : Int32) -> Int32 {
  if mode == 31 {
    3
  } else if mode == 8 {
    7
  } else {
    mode
  }
}

///|
fn sd_header_pos(mode : Int32, s : String) -> String {
  let p = "(p : Num)"
  match mode {
    2 => p
    3 => "align_byte(\{p}+3)"
    31 => "align_byte(\{p}+3)+16"
    4 => "align_byte(\{p}+3)+32"
    5 => "\{p}+3"
    6 => "\{p}+3+14+3*sd_at(\{s},100)"
    _ => "\{p}+3+14+3*sd_at(\{s},96)"
  }
}

///|
fn sd_header_tree(s : String, c : String) -> String {
  "cl_lengths(\{c},(p : Num)+3+14,sd_at(\{s},96))"
}

///|
fn sd_header_width(mode : Int32) -> Int32 {
  if mode == 3 || mode == 31 {
    16
  } else if mode == 5 {
    14
  } else {
    3
  }
}

///|
fn sd_header_state(mode : Int32, s : String, c : String, q : String) -> String {
  let p = "(p : Num)"
  let a = sd_header_pos(mode, s)
  let get = (i : Int32) => "sd_at(\{s},\{i})"
  let common = "\{get(12)} == \{sd_header_phase(mode)}"
  let field = "sd_field_prefix(\{s},\{c},\{a},\{q},\{sd_header_width(mode)})"
  let empty = "\{get(104)} == 0"
  if mode == 2 {
    return "\{common} && \{empty} && \{field}"
  }
  let past = "\{common} && \{p}+3 <= \{q} && \{get(16)} == stream_bit(\{c},\{p})"
  let tag = "le_bits(\{c},\{p}+1,2)"
  let sub = "\{get(108)} == \{if mode == 31 {1} else {0}}"
  if mode == 3 || mode == 31 || mode == 4 {
    let stored = "\{past} && \{tag} == 0 && \{empty} && \{sub}"
    let len = "le_bits(\{c},align_byte(\{p}+3),16)"
    if mode == 4 {
      return "\{stored} && \{len}+le_bits(\{c},align_byte(\{p}+3)+16,16) == 65535 && \{get(80)} == \{len} && \{q} == \{a} && \{get(68)} == 0 && \{get(76)} == 0"
    }
    let extra = if mode == 31 { " && \{get(80)} == \{len}" } else { "" }
    return "\{stored}\{extra} && \{field}"
  }
  let dynamic = "\{past} && \{tag} == 2 && \{sub}"
  if mode == 5 {
    return "\{dynamic} && \{empty} && \{field}"
  }
  let counts = sd_counts_bits(s, c, p + "+3")
  if mode == 6 {
    return "\{dynamic} && \{counts} && \{empty} && sd_widths(\{s},576,cl_lengths(\{c},\{p}+3+14,\{get(100)})) && \{field}"
  }
  "\{dynamic} && \{counts} && sd_rle_prefix(\{s},\{c},\{a},\{q},\{sd_header_tree(s,c)},\{get(88)}+\{get(92)})"
}

///|
fn sd_header_stage_rule(mode : Int32) -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let q = "(q : Num)"
  let prefix_ = "sd_header_prefix(\{s},\{c},(p : Num),\{q},NIL)"
  let guard_ = "sd_at(\{s},12) == \{sd_header_phase(mode)}" +
    (if mode == 3 || mode == 31 {
      " && sd_at(\{s},108) == \{if mode == 31 {1} else {0}}"
    } else {
      ""
    })
  let stage = sd_header_state(mode, s, c, q)
  let rules = ["sd_header_prefix", "sd_dynamic_prefix", "sd_stored_prefix"].map(
    thm,
  )
  if mode != 4 {
    sd_all(
      "sd_header_stage_\{mode}",
      "\{guard_} → (\{prefix_} == (\{stage}))",
      seq([
        gen,
        @tactics.disch_tac,
        @logic.split_conjs(),
        arw(rules),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        rw([]),
        g => @tactics.accept_tac(@class.taut(g.1))(g),
      ]),
    )
  } else {
    sd_all(
      "sd_header_stage_4",
      "\{stage} → \{prefix_}",
      seq([
        gen,
        @tactics.disch_tac,
        @logic.split_conjs(),
        arw(
          rules +
          [@lists.thm("LENGTH"), @wasm.thm("take"), @arith.thm("ADD_CLAUSES")],
        ),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        arw([]),
        @int.asm_arith_tac,
      ]),
    )
  }
}

///|
fn sd_header_stages() -> Unit raise {
  for mode in [2, 3, 31, 4, 5, 6, 7] {
    sd_header_stage_rule(mode)
  }
}

///|
fn sd_rle_bounds() -> Unit raise {
  let c = "(c : \{bs})"
  let s = sd_state
  let p = "(p : Num)"
  let a = "(a : Num)"
  let tree = "(tree : \{sd_ns})"
  let target = "(target : Num)"
  let lens = "(lens : \{sd_ns})"
  let b = "(b : Num)"
  let r = "sd_at(\{s},104)"
  let _ = lemma(
    "sd_rle_bounds",
    "∀ state : \{bs}, ∀ c : \{bs}, ∀ p : Num, ∀ q : Num, ∀ tree : \{sd_ns}, ∀ target : Num, " +
    "sd_rle_prefix(state,c,p,q,tree,target) → p <= q && q <= 8*LENGTH(c)",
    seq([
      gen,
      @class.asm_cases_tac(tm("\{r} == 0")),
      arw([thm("sd_rle_prefix")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact(
        "sd_runs_replay",
        ["(k : Num)", c, "(NIL : \{bs})", p, tree, target, a, lens],
        arw([]),
      ),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(ths([thm("sd_field_prefix"), thm("sd_code_prefix")])),
      ),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      sd_fact(
        "sd_symbol_extension",
        [c, "(NIL : \{bs})", a, tree, "7", r, b],
        arw([]),
      ),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_header_limits() -> Unit raise {
  let s = sd_state
  let get = (i : Int32) => "sd_at(\{s},\{i})"
  let ph = get(12)
  let r = get(104)
  let _ = lemma(
    "sd_header_limits",
    "∀ state : \{bs}, sd_running(state) → \{get(88)} <= 286 && \{get(92)} <= 32 && \{get(96)} <= 19 && " +
    "(\{ph} == 6 → \{get(100)} < \{get(96)}) && (\{ph} == 7 → \{r} == 0 || 16 <= \{r}) && (\{ph} == 3 → \{get(108)} == 0 || \{get(108)} == 1)",
    seq([
      gen,
      @tactics.disch_then(t => {
        let f = sd_unfold("sd_running", t)
        let bounds = sd_unfold("sd_private", f[3])
        return seq([
          rw(bounds[8:11].to_owned()),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.disch_then(u => {
            let law = @equal.conv_rule(
              @calc_num.num_reduce_conv,
              @simp.rewrite_rule(ths([u]))(f[4]),
            )
            seq([@tactics.mp_tac(law), rw([]), @int.arith_tac])
          }),
        ])
      }),
    ]),
  )
}

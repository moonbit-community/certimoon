// The cursor at entry is immediately past BFINAL and BTYPE. Keep the
// original header's continuation until both alphabets have been checked.

///|
let dyn_args = "seed,win,input,LENGTH(buf),fuel,start,hist,last"

///|
let dy_prior = "3 <= start && 8*LENGTH(input)-start < fuel && 8*LENGTH(input)-start < outer"

///|
fn dynamic_rules() -> Unit raise {
  let a = "seed,win,input,cap,fuel,start,hist,last"
  let call = (expr : String) => {
    "zcommit(input,cap,ZState(start-3,hist,Header),(t : ZState) => zscan(fuel,seed,win,input,cap,t),\{expr})"
  }
  def(
    "zbegin",
    "zbegin(\{a}) == " + call("block_command(input,start,hist,last == 1,2)"),
  )
  def(
    "ztrees",
    "ztrees(\{a},trees) == " + call("dynamic_command(hist,last == 1,trees)"),
  )
  def("zexpanded", "zexpanded(\{a},nll,x) == ztrees(\{a},dynamic_trees(nll,x))")
  def(
    "zcheck_cl",
    "zcheck_cl(\{a},nll,nd,p,tree) == ztrees(\{a},expand_trees(input,p,nll,nd,tree))",
  )
  let _ = lemma(
    "zbegin_scan",
    scan_vars +
    "p+3 <= 8*LENGTH(input) && le_bits(input,p+1,2) == 2 → zscan(SUC(fuel),seed,win,input,cap,ZState(p,hist,Header)) == zbegin(seed,win,input,cap,fuel,p+3,hist,stream_bit(input,p))",
    seq([
      strip(),
      arw([
        thm("zbegin"),
        thm("zscan"),
        thm("seed_command"),
        thm("phase_command"),
        thm("history"),
        thm("cursor"),
        thm("zphase"),
        thm("in_bits"),
        arith("∀ p : Num, p+3-3 == p"),
      ]),
    ]),
  )
  for k in [3, 4, 5, 6, 8] {
    let mask = (1 << k) - 1
    let _ = lemma(
      "zbits_\{k}",
      "∀ input : \{bs}, ∀ p : Num, ∀ b : Num, \{k} <= b && b <= 31 → word_and((word(le_bits(input,p,b)) : Word[32]),word(\{mask})) == word(le_bits(input,p,\{k}))",
      seq([
        strip(),
        @tactics.mp_tac(
          at("zconsume", [source, "(p : Num)", "(b : Num)", "\{k}"]),
        ),
        @tactics.conv_tac(@words.word_reduce_conv),
        arw([]),
        strip(),
        arw([]),
      ]),
    )
  }
}

///|
fn head_block() -> @kernel.Term raise {
  let phase = @kernel.rand(@basics.dest_list(member_ops()).head().unwrap())
  let head = @kernel.rand(@basics.dest_list(phase).head().unwrap())
  if source_leaf() {
    @kernel.rand(@basics.dest_list(head).head().unwrap())
  } else {
    head
  }
}

///|
fn head_tail() -> Array[@kernel.Term] raise {
  split_loop(head_block()).2
}

///|
fn head_if() -> Int32 raise {
  for i, op in head_tail() {
    if @logic.head_name(op) == "If" {
      return i
    }
  }
  raise Failure("missing BTYPE dispatch")
}

///|
fn dyn_parts(
  index : Int32,
) -> (Array[@kernel.Term], @kernel.Term, Array[@kernel.Term]) raise {
  let mut ops = if source_leaf() {
    let phase = @kernel.rand(@basics.dest_list(member_ops()).head().unwrap())
    let head = @kernel.rand(@basics.dest_list(phase).head().unwrap())
    @basics.dest_list(head).to_array()[1:].to_owned()
  } else {
    head_tail()[head_if() + 1:].to_owned()
  }
  for i in 0..<=index {
    let parts = loop_parts(ops)
    if i == index {
      return parts
    }
    ops = parts.2
  }
  raise Failure("missing dynamic loop")
}

///|
fn dyn_labels() -> Array[String] {
  [tokens(), end_block()] + outer_labels()
}

///|
fn plain_entry() -> String {
  registers(
    ["mode"],
    "mode < 2 && b < 8 && \{remaining} < outer && \{remaining} < fuel && (if mode == 1 { zscan(fuel,seed,win,input,LENGTH(buf),ZState(p,hist,Tokens(last == 1,fixed_litlen_lengths,fixed_dist_lengths))) } else {zstored(seed,win,input,LENGTH(buf),fuel,i,hist,last)}) == \{res}",
    [(9, "mode"), (23, "mode")],
  )
}

///|
fn dyn_entry() -> String {
  registers(
    [],
    "3 <= p && b < 8 && \{remaining} < outer && \{remaining} < fuel && zbegin(seed,win,input,LENGTH(buf),fuel,p,hist,last) == \{res}",
    [(23, "2")],
  )
}

///|
fn plain_labels() -> Array[String] {
  [dyn_entry()] + dyn_labels()
}

///|
fn plain_choose() -> Fragment raise {
  let test_ = (n : Int32) => {
    seq([
      comparisons(),
      have("(mode : Num) == \{n}", @int.asm_arith_tac),
      @logic.subst_only("mode"),
      both([arith("!(0 == 1)")]),
    ])
  }
  let fixed = seq([
    test_(1),
    have("SUC((fuel : Num)-1) == fuel", @int.asm_arith_tac),
    witnesses({
      "mode": "1",
      "ll": "fixed_litlen_lengths",
      "dl": "fixed_dist_lengths",
      "fuel": "(fuel : Num)-1",
    }),
    arw([thm("zbooks")]),
    calc(),
    arw([]),
    @int.asm_arith_tac,
  ])
  let stored = seq([
    test_(0),
    get_fact("zalign", ["(p : Num)", "(b : Num)", "(i : Num)"]),
    witnesses({ "p": "8*(i : Num)", "b": "0" }),
    arw([thm("le_bits")]),
    @int.asm_arith_tac,
  ])
  cut(
    "zplain_choose",
    plain_entry(),
    stored_ops()[:12].to_owned(),
    stored_at(),
    plain_labels(),
    [fixed, stored],
  )
}

///|
fn plain_arm() -> Fragment raise {
  plain_choose().then_(stored_checks()).then_(stored_copy()).guarded()
}

// The checksum adapter does not reset its seed or change the slice.
// The result of encode_block is a single i32 (including a capacity
// failure). The only extra instruction is the identity call at index 7.

///|
fn ops(f : Contract) -> Array[@kernel.Term] raise {
  @basics.dest_list(@wasm.code_of_wat(stream_manifest.functions[f.index].wat)).to_array()
}

///|
fn word(s : String) -> String {
  "(\{s} : Word[32])"
}

///|
fn put_cell(off : Int32, x : String) -> String {
  "pts(val(word_add((p : Word[32]),word(\{off}))),serialise_i32(\{word(x)}))"
}

///|
let reports : Array[Int32] = [0, 4, 32]

///|
let counters : Array[String] = ["used", "made", "status"]

///|
let previous : Array[String] = ["used0", "made0", "status0"]

///|
fn report_contract() -> Contract {
  let params = ["p"] + counters
  let mem = (xs : Array[String]) => {
    region(xs.mapi((i, x) => put_cell(reports[i], x)))
  }
  exact_contract(
    27,
    params + previous,
    [],
    params,
    ["status"],
    mem(previous),
    mem(counters),
  )
}

///|
fn Piece::entry(self : Piece) -> @kernel.Term raise {
  @logic.triple_l_terms(@kernel.concl(self.safe)).0
}

///|
fn Piece::exit_(self : Piece) -> @kernel.Term raise {
  @logic.triple_l_terms(@kernel.concl(self.safe)).2
}

///|
fn report_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let instructions = ops(f)
  let regs = ["p"] + counters
  let cells = previous.mapi((i, x) => put_cell(reports[i], x))
  let mut from = a[5]
  let steps = []
  for i, off in reports {
    let fr = region(cells[:i].to_owned() + cells[i + 1:].to_owned())
    let args = [
      word("p"),
      word("word(\{off})"),
      word(counters[i]),
      word(previous[i]),
      fr,
    ]
    let write = ctx.call(body, "write", args, regs)
    let load = scalar_piece(
      "report_args_\{i}",
      body,
      from,
      instructions[4 * i:4 * i + 3].to_owned(),
      write.entry(),
    )
    steps.push(load.then_(write))
    from = write.exit_()
    cells[i] = put_cell(off, counters[i])
  }
  let last = scalar_piece(
    "report_result",
    body,
    from,
    instructions[12:].to_owned(),
    a[7],
  )
  ctx.finish(f, steps[0].then_(steps[1]).then_(steps[2]).then_(last))
}

///|
fn adapter_contract(target : String) -> Contract raise {
  let (vars, _, pre, post) = @deflateproof.block_contract(target)
  let crc = target == "fold"
  let name = if crc {
    "crc_slice"
  } else {
    target.replace_all(old="encode_block", new="block_raw")
  }
  { name, index: if crc { 34 } else { 30 }, vars, pre, post, }
}

///|
fn adapter_body(
  ctx : Calls,
  f : Contract,
  target : String,
) -> @kernel.Thm raise {
  let (_, params, _, _) = @deflateproof.block_contract(target)
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let instructions = ops(f)
  let call = ctx.call(body, target, f.terms(), params)
  let start = scalar_piece(
    f.name + "_args",
    body,
    a[5],
    instructions[:params.length()].to_owned(),
    call.entry(),
  )
  let end_ = if f.index == 30 {
    raw_result(ctx, f, params, call.exit_())
  } else {
    scalar_piece(f.name + "_result", body, call.exit_(), [], a[7])
  }
  ctx.finish(f, start.then_(call).then_(end_))
}

///|
fn raw_result(
  ctx : Calls,
  f : Contract,
  params : Array[String],
  before : @kernel.Term,
) -> Piece raise {
  let body = tm(f.goal())
  let q = f.abbrev("post")
  let x = word("answer")
  let fr = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => \{q}(\{values([x])},gs,ms,h)"
  let post = thm("se_" + f.name + "_post")
  let bind = "∀ result : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, "
  let rhs = "∃ answer : Word[32], result == \{values(["answer"])}"
  let choose = @tactics.first_assum(t => {
    let (left, right) = @kernel.dest_eq(@kernel.concl(t))
    if !@basics.aconv(left, tm("(result : List[Value])")) {
      return @tactics.no_tac
    }
    let one = @basics.dest_list(right).head().unwrap()
    seq([
      @tactics.exists_tac(@kernel.rand(@kernel.rand(one))),
      @tactics.accept_tac(t),
    ])
  })
  let shape = lemma(
    "se_" + f.name + "_result",
    f.bind() + bind + "\{q}(result,gs,ms,h) → (\{rhs})",
    seq([rw([post]), strip, choose]),
  )
  let pointer = ctx.call(body, "pointer", [x, "true", fr], params)
  let same = seq([
    rw([@lists.thm("APPEND")]),
    gen,
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    @logic.subst_vars(),
    @tactics.first_assum(t => {
      @logic.solve(seq([@tactics.mp_tac(t), rw([post])]))
    }),
  ])
  let keep = finish_at(body).pre(pointer.exit_(), same)
  let hidden = pointer.then_(keep).hide(x, "word")
  let proof = seq([
    @simp.pure_rewrite_tac(ths([@lists.thm("APPEND")])),
    gen,
    @tactics.disch_then(
      @tactics.choose_then(t => {
        let (v, rest) = @bool.conj_pair(t)
        let (lc, result) = @bool.conj_pair(rest)
        let res = @kernel.rand(@kernel.concl(v))
        let argv = f.terms().map(tm) +
          [res] +
          ["(gs : List[Value])", "(ms : Num)", "(h : " + heap + ")"].map(tm)
        let one = @bool.mp(
          normal(
            @simp.pure_rewrite_rule(ths([post]))(
              @bool.specl(@list.List(argv), shape),
            ),
          ),
          result,
        )
        seq([
          @tactics.assume_tac(v),
          @tactics.assume_tac(lc),
          @tactics.assume_tac(result),
          @tactics.strip_assume_tac(one),
          @tactics.exists_tac(tm(x)),
          @tactics.exists_tac(tm(values([x]))),
          @logic.subst_vars(),
          arw([post]),
        ])
      }),
    ),
  ])
  hidden.pre(before, proof)
}

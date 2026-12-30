// Index 15. Each path of the extracted token dispatcher is an expression
// over the entry words, the two canonical tables and the input slice.
// The expressions propose a result and a new memory predicate. Every
// instruction, including the saved stack of a nested If, is replayed.

///|
let sd_tok_args : Array[String] = ["p", "src", "off", "len"]

///|
let sd_tok_offsets : Array[Int32] = [
  0, 48, 52, 64, 68, 72, 76, 16, 56, 80, 84, 108, 112, 116, 44,
]

///|
let sd_tok_words : Array[String] = [
  "used0", "hold0", "bits0", "acc0", "got0", "code0", "depth0", "last", "hist0",
  "count0", "dist0", "sub", "base0", "extra0", "win0",
]

///|
let sd_tok_buffers : Array[String] = ["input", "left", "right"]

///|
let sd_tok_initial : Array[String] = sd_tok_words.map(word)

///|
let sd_tok_params : Array[String] = sd_tok_args.map(word) +
  Array::make(8, word("word(0)"))

///|
let sd_tok_guard : String = "val(\{word("depth0")}) < 15 && val(\{word("used0")}) <= val(\{word("len")}) && val(len) == LENGTH((input : \{bs})) && " +
  "val(\{sd_fbase})+LENGTH(input) <= 4294967296 && " +
  "val(word_add(\{word("p")},word(4096)))+LENGTH(\{sd_lrows}) <= 4294967296 && 192+2*val(\{word("word(288)")}) <= LENGTH(left) && " +
  "val(word_add(p,word(5120)))+LENGTH(\{sd_drows}) <= 4294967296 && 192+2*val(\{word("word(32)")}) <= LENGTH(right)"

///|
let sd_tok_output = "sd_token_result(\{sd_tok_args.map(word).join(",")},\{sd_tok_initial.join(",")},(input : \{bs}),\{sd_lrows},\{sd_drows},(fp : \{rty}))"

///|
fn sd_tok_cells(ws : Array[String], omit~ : Array[Int32] = []) -> Array[String] {
  let cells = []
  for i, j in sd_tok_offsets {
    if !omit.contains(j) {
      cells.push(
        if i < 7 {
          "pts(val(\{word("p")})+\{j},serialise_i32(\{word(ws[i])}))"
        } else {
          put_cell(j, ws[i])
        },
      )
    }
  }
  if !omit.contains(-1) {
    cells.push("pts(val(\{sd_fbase}),(input : \{bs}))")
  }
  if !omit.contains(4096) {
    cells.push("pts(val(word_add(\{word("p")},word(4096))),\{sd_lrows})")
  }
  if !omit.contains(5120) {
    cells.push("pts(val(word_add(\{word("p")},word(5120))),\{sd_drows})")
  }
  cells
}

///|
fn sd_tok_mem(ws : Array[String]) -> String {
  sd_keep_frame(sd_tok_guard, sd_tok_cells(ws))
}

///|
priv struct TokState {
  regs : Array[String]
  cells : Array[String]
  phase : Int32
}

///|
fn TokState::view(self : TokState, stack : Array[String]) -> @kernel.Term raise {
  sd_exp_view(
    self.regs,
    stack,
    if self.phase == 0 {
      sd_tok_mem(self.cells)
    } else {
      sd_hdr_mem(self.phase, self.cells)
    },
  )
}

///|
priv enum TokCut {
  Invoke(
    Array[@kernel.Term],
    String,
    Array[String],
    Array[String],
    Array[String],
  )
  Pick(
    Array[@kernel.Term],
    TokState,
    String,
    @kernel.Term,
    Array[String],
    TokSpan,
    TokSpan,
  )
}

///|
priv struct TokSpan {
  first : TokState
  cuts : Array[TokCut]
  tail : Array[@kernel.Term]
  end_ : TokState
  stack : Array[String]
}

///|
priv enum TokPath {
  Result(TokSpan, Bool)
  Resume(TokSpan, TokPath)
  Test(TokSpan, @kernel.Term, TokPath, TokPath, Bool)
}

///|
fn sd_tok_number(x : String) -> Int32 raise {
  @nums.dest_small_numeral(@kernel.rand(tm(word(x)))).to_int()
}

///|
fn sd_tok_index(offsets : Array[Int32], j : Int32) -> Int32 raise {
  for i, k in offsets {
    if j == k {
      return i
    }
  }
  raise Failure("token cell \{j}")
}

///|
fn sd_tok_call(
  phase : Int32,
  index : Int32,
  stack : Array[String],
  cells : Array[String],
) -> (String, Array[String], Array[String]) raise {
  let argc = decoder_manifest.functions[index].params.length()
  let prefix = stack[:stack.length() - argc].to_owned()
  let args = stack[prefix.length():].to_owned().map(word)
  for _ in 0..<argc {
    ignore(stack.pop())
  }
  let offsets = if phase == 0 { sd_tok_offsets } else { sd_hdr_offsets }
  let frame = (skip : Array[Int32]) => {
    if phase == 0 {
      sd_keep_frame(sd_tok_guard, sd_tok_cells(cells, omit=skip))
    } else {
      sd_hdr_mem(phase, cells, omit=skip)
    }
  }
  match index {
    12 | 39 => {
      let j = sd_tok_number(args[1])
      let i = sd_tok_index(offsets, j)
      let old = cells[i]
      let saved = frame([j])
      if index == 12 {
        stack.push(old)
      } else {
        cells[i] = args[2]
      }
      (roles[index], args + [old, saved], prefix)
    }
    22 => sd_rle_expand(args, cells, stack, prefix)
    24 => {
      stack.push("sd_permute(\{args[0]})")
      ("cl_order", args + [frame([])], prefix)
    }
    5 => {
      stack.push("wasm_bool(\{sd_cl_good})")
      sd_cl_build(args, cells, prefix)
    }
    23 => {
      let call = sd_fx_tables(args, cells, prefix)
      stack.push("wasm_bool(\{sd_fx_good()})")
      call
    }
    38 => sd_hdr_fill(phase, args, cells, prefix)
    27 => {
      let last = cells[7]
      stack.push("(if \{last} == word(1) { word(10) } else { word(2) })")
      (roles[index], args + [last, frame([16])], prefix)
    }
    1 | 4 => {
      let h = index == 4
      let tab = if h { sd_tok_number(args[4]) } else { -1 }
      let names = if h { [0, 1, 2, 5, 6] } else { [0, 1, 2, 3, 4] }
      let init = names.map(i => cells[i])
      let omit = names.map(i => offsets[i]) + [-1, tab]
      let saved = frame(omit)
      let input = "(input : \{bs})"
      let rows = if tab == 640 {
        sd_cl_rows
      } else if tab == 4096 {
        sd_lrows
      } else {
        sd_drows
      }
      let mut t = if h {
        "sd_search(15-val(\{init[4]}),\{args[3]},\{input},\{rows},\{args[5]},\{init.join(",")})"
      } else {
        "sd_fread(val(\{args[4]}),\{args[4]},\{args[3]},\{input},\{init.join(",")})"
      }
      let updated = Array::makei(5, i => {
        let first = if !h && i == 4 { t } else { "FST(\{t})" }
        t = "SND(\{t})"
        first
      })
      let partial = if h {
        "\{t} == \{sd_hshort}"
      } else {
        "word_ugt(\{args[4]},\{updated[4]})"
      }
      for i, k in names {
        cells[k] = if i < 3 {
          updated[i]
        } else {
          "(if \{partial} { \{updated[i]} } else { word(0) })"
        }
      }
      stack.push(
        if h {
          t
        } else {
          "(if \{partial} { \{sd_hshort} } else { \{updated[3]} })"
        },
      )
      let extra = if h { [input, rows] } else { [input] }
      (roles[index], args + init + extra + [saved], prefix)
    }
    _ => raise Failure("unexpected token call \{index}")
  }
}

///|
fn sd_token_span(
  ins : Array[@kernel.Term],
  first : TokState,
) -> (TokSpan, Int32) raise {
  let regs = first.regs.copy()
  let cells = first.cells.copy()
  let cuts = []
  let stack : Array[String] = []
  let mut start = 0
  let mut stop = ins.length()
  for i, op in ins {
    match @logic.head_name(op) {
      "Local_get" => stack.push(regs[sd_index(op)])
      "Local_set" => regs[sd_index(op)] = stack.pop().unwrap()
      "Local_tee" => regs[sd_index(op)] = stack[stack.length() - 1]
      "EConstNum" =>
        stack.push(
          "word(" +
          @nums.dest_small_numeral(@kernel.rand(@kernel.rand(@kernel.rand(op)))).to_string() +
          ")",
        )
      "Call" => {
        let (name, args, prefix) = sd_tok_call(
          first.phase,
          sd_index(op),
          stack,
          cells,
        )
        cuts.push(
          Invoke(ins[start:i].to_owned(), name, args, regs.copy(), prefix),
        )
        start = i + 1
      }
      "If" => {
        if @logic.head_name(@kernel.rand(parts(op)[0])) == "NONE" {
          stop = i
          break
        }
        let c = word(stack.pop().unwrap())
        let state = TokState::{
          phase: first.phase,
          regs: regs.copy(),
          cells: cells.copy(),
        }
        let (y, _) = sd_token_span(sd_arms(op, 1), state)
        let (n, _) = sd_token_span(sd_arms(op, 2), state)
        for arm in [y, n] {
          assert_eq(arm.stack.length(), 1)
          assert_eq(arm.end_.cells, cells)
          assert_eq(arm.end_.regs, regs)
        }
        cuts.push(
          Pick(ins[start:i].to_owned(), state, c, op, stack.copy(), y, n),
        )
        start = i + 1
        stack.push(
          "(if \{c} == word(0) { \{n.stack[0]} } else { \{y.stack[0]} })",
        )
      }
      "Return" => {
        stop = i
        break
      }
      "Relop" | "Binop" | "Testop" | "Select" => {
        let expr = sd_word_result(op, stack)
        stack.push(expr)
      }
      tag => raise Failure("unexpected token instruction " + tag)
    }
  }
  (
    {
      first,
      cuts,
      tail: ins[start:stop].to_owned(),
      end_: { phase: first.phase, regs, cells, },
      stack,
    },
    stop,
  )
}

///|
fn sd_token_path(ins : Array[@kernel.Term], state : TokState) -> TokPath raise {
  let (span, i) = sd_token_span(ins, state)
  if i == ins.length() {
    if state.phase >= 7 {
      assert_true(span.stack.length() <= 1)
    } else {
      assert_true(span.stack.is_empty())
    }
    return Result(span, false)
  }
  let op = ins[i]
  assert_eq(span.stack.length(), 1)
  if @logic.head_name(op) == "Return" {
    assert_eq(i + 1, ins.length())
    return Result(span, true)
  }
  let y = sd_token_path(sd_arms(op, 1), span.end_)
  let onward = i + 1 < ins.length()
  if onward {
    assert_true(sd_arms(op, 2).is_empty())
  }
  let n = sd_token_path(
    if onward {
      ins[i + 1:].to_owned()
    } else {
      sd_arms(op, 2)
    },
    span.end_,
  )
  Test(span, op, y, n, onward)
}

///|
fn TokPath::output(self : TokPath) -> String {
  let phase = match self {
    Result(span, _) | Test(span, _, _, _, _) | Resume(span, _) =>
      span.first.phase
  }
  if phase == 0 {
    sd_tok_output
  } else {
    sd_hdr_output(phase)
  }
}

///|
fn TokPath::result(self : TokPath) -> String {
  match self {
    Resume(_, rest) => rest.result()
    Result(span, ret) => {
      let v = if ret || span.first.phase >= 7 {
        span.stack[0]
      } else {
        "word(8)"
      }
      let mem = if span.first.phase == 0 {
        region(sd_tok_cells(span.end_.cells))
      } else {
        sd_hdr_final(span.end_)
      }
      if span.first.phase >= 7 {
        "(\{sd_rle_limit(span.end_.cells)},\{word(v)},\{mem})"
      } else {
        "(\{word(v)},\{mem})"
      }
    }
    Test(span, _, y, n, _) =>
      "(if \{word(span.stack[0])} == word(0) { \{n.result()} } else { \{y.result()} })"
  }
}

///|
fn TokPath::expected(self : TokPath) -> @kernel.Term raise {
  tm("\{self.output()} == \{self.result()}")
}

///|
fn sd_token_contract() -> (Contract, TokPath) raise {
  let instructions = @basics.dest_list(
    @wasm.code_of_wat(decoder_manifest.functions[20].wat),
  ).to_array()
  let path = sd_token_path(
    instructions[:instructions.length() - 1].to_owned(),
    { phase: 0, regs: sd_tok_params, cells: sd_tok_initial, },
  )
  def("sd_token_result", "\{sd_tok_output} == \{path.result()}")
  path.formulas()
  let f = exact_contract(
    20,
    sd_tok_args + sd_tok_words,
    sd_tok_buffers.map(v => v + " : " + bs),
    sd_tok_args,
    ["FST(\{sd_tok_output})"],
    region(sd_tok_cells(sd_tok_initial)),
    "SND(\{sd_tok_output})",
    req=sd_tok_guard,
  )
  (f, path)
}

///|
fn sd_tok_id(serial : Ref[Int32]) -> String {
  serial.val += 1
  if serial.val < 1000 {
    "token_part_\{serial.val}"
  } else {
    "header_part_\{serial.val}"
  }
}

///|
fn TokSpan::prove(
  self : TokSpan,
  ctx : Calls,
  body : @kernel.Term,
  serial : Ref[Int32],
) -> Piece raise {
  let rws = sd_exp_rws() + sd_hdr_rws(self.first.phase)
  let mut from = self.first.view([])
  let mut after = self.first.restore_rows()
  let steps = []
  for cut in self.cuts {
    match cut {
      Invoke(code, name, args, regs, prefix) => {
        if name == "build" {
          let unfold = sd_cl_unfold(self.first, body, serial)
          steps.push(unfold)
          from = unfold.exit_()
        }
        let call = ctx.call(body, name, args, regs, prefix~)
        let prepare = if name == "expand" {
          sd_rle_enter(self, body, serial, from, code, args, call)
        } else {
          scalar_piece(
            sd_tok_id(serial),
            body,
            from,
            code,
            call.entry(),
            rws~,
            vcs=after,
          )
        }
        after = if self.first.phase == 2 &&
          name == "put_entry" &&
          [48, 52].contains(sd_tok_number(args[1])) {
          [sd_fx_normalize()]
        } else if name == "build" ||
          (
            self.first.phase == 6 &&
            self.first.cells.length() == 21 &&
            name == "put_entry"
          ) {
          [
            seq([
              sd_witness(["(built : \{bs})"]),
              @tactics.rule_assum_tac(@simp.rewrite_rule(ths(rws))),
              arw(rws),
              @tactics.first_assum(t => @tactics.accept_tac(t)),
            ]),
          ]
        } else if name == "tables" {
          [
            seq([
              sd_witness(["(a : \{bs})", "(b : \{bs})"]),
              arw(rws),
              @tactics.first_assum(t => @tactics.accept_tac(t)),
            ]),
          ]
        } else {
          []
        }
        steps.push(prepare.then_(call))
        from = call.exit_()
      }
      Pick(code, state, c, op, prefix, y, n) => {
        let positive = y.prove(ctx, body, serial)
        let negative = n.prove(ctx, body, serial)
        let v = "if \{c} == word(0) { \{n.stack[0]} } else { \{y.stack[0]} }"
        let choose = branch(
          op,
          c,
          positive,
          negative,
          state.view(prefix + [v]),
          prefix~,
        )
        let prepare = scalar_piece(
          sd_tok_id(serial),
          body,
          from,
          code,
          choose.entry(),
          rws~,
          vcs=after,
        )
        after = []
        steps.push(prepare.then_(choose))
        from = choose.exit_()
      }
    }
  }
  let tail = scalar_piece(
    sd_tok_id(serial),
    body,
    from,
    self.tail,
    self.end_.view(self.stack),
    rws~,
    vcs=after,
  )
  steps.rev_fold(init=tail, (rest, step) => step.then_(rest))
}

///|
fn Piece::implied_by(
  self : Piece,
  goal : @kernel.Term,
  test_ : @kernel.Term,
  expect : @kernel.Term,
) -> Piece raise {
  let implication = @tactics.prove(
    @bool.mk_imp(goal, @bool.mk_imp(test_, expect)),
    seq([@tactics.disch_tac, @tactics.disch_tac, arw([])]),
  )
  let fact = @bool.undisch(@bool.undisch(implication))
  {
    safe: @bool.prove_hyp(fact, self.safe),
    term: @bool.prove_hyp(fact, self.term),
  }
}

///|
fn TokPath::prove(
  self : TokPath,
  ctx : Calls,
  body : @kernel.Term,
  serial : Ref[Int32],
  post : @kernel.Term,
) -> Piece raise {
  let goal = self.expected()
  match self {
    Resume(span, _) => {
      let expr = span.prove(ctx, body, serial)
      expr.arm_end(
        "\{self.output()} == \{self.result()}",
        post,
        seq([arw([thm("st")]), strip, arw([])]),
      )
    }
    Result(span, ret) => {
      let expr = span.prove(ctx, body, serial)
      let result = if ret {
        sd_witness(["(NIL : List[Value])", values(span.stack)])
      } else {
        @tactics.all_tac
      }
      expr.arm_end(
        "\{self.output()} == \{self.result()}",
        if ret {
          tm(@logic.sa_false)
        } else {
          post
        },
        seq([
          gen,
          @tactics.disch_tac,
          result,
          arw([@pair.thm("FST"), @pair.thm("SND"), @lists.thm("APPEND")]),
          @tactics.pop_assum(t => @tactics.mp_tac(t)),
          strip,
          arw([]),
        ]),
        returns=ret,
      )
    }
    Test(span, op, y, n, onward) => {
      let expr = span.prove(ctx, body, serial)
      let c = word(span.stack[0])
      let yes = y
        .prove(ctx, body, serial, post)
        .implied_by(goal, tm("!(\{c} == word(0))"), y.expected())
      let no = n.prove(ctx, body, serial, post)
      if onward {
        let continuation = no.guarded(n.expected())
        let rest = if span.first.phase == 6 &&
          @basics.aconv(tm("\{c} == word(0)"), tm(sd_cl_success())) {
          continuation.guarded(tm(sd_cl_success()))
        } else {
          continuation
        }
        let plain = span.end_.view([])
        let empty = scalar_piece(
          sd_tok_id(serial),
          body,
          plain,
          [],
          plain,
          rws=sd_exp_rws(),
          vcs=span.end_.restore_rows(),
        )
        let gate = branch(op, c, yes, empty, rest.entry(), hyp=goal)
        expr.then_(gate).then_(rest)
      } else {
        let negative = no.implied_by(goal, tm("\{c} == word(0)"), n.expected())
        expr.then_(branch(op, c, yes, negative, post, hyp=goal))
      }
    }
  }
}

///|
fn sd_token_body(
  ctx : Calls,
  f : Contract,
  path : TokPath,
) -> @kernel.Thm raise {
  let body = arbitrary_labels(tm(f.goal()))
  let a = parts(@basics.strip_forall(body).1)
  let code = ops(f)
  let post = tm(
    "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs == NIL && FST(\{sd_tok_output}) == word(8) && SND(\{sd_tok_output})(gs,ms,h)",
  )
  let push = @bool.ispecl(
    @list.List([post, @kernel.rand(code[code.length() - 1])]),
    thm("sl_const"),
  )
  let b = parts(@kernel.concl(push))
  let weaken = @bool.ispecl(
    @list.List([post, post, b[1], b[2], a[7]]),
    thm("sl_conseq"),
  )
  let exit = @bool.mp(
    weaken,
    @tactics.prove(
      @basics.dest_imp(@kernel.concl(weaken)).0,
      seq([
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([rw([]), @tactics.all_tac]),
        ),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([@tactics.accept_tac(push), @tactics.all_tac]),
        ),
        @logic.beta_goal(),
        strip,
        arw([@lists.thm("APPEND")]),
      ]),
    ),
  )
  let target = @basics.list_mk_icomb(
    "sl_triple_g",
    @list.List(a[:5].to_owned() + [post, b[1], a[7], a[8]]),
  )
  let close = @tactics.prove(
    target,
    seq([
      @tactics.match_mp_tac(thm("sl_triple_g_of")),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @logic.call_free_tac(),
          seq([
            @tactics.match_mp_tac(thm("sl_triple_l_of")),
            @tactics.accept_tac(exit),
          ]),
        ]),
      ),
    ]),
  )
  let end_ = Piece::{
    safe: normal(close),
    term: @logic.term_of_bound(module_ok(), normal(close)),
  }
  let tree = path.prove(ctx, body, Ref::{ val: 0, }, post)
  let start = scalar_piece(
    "token_entry",
    body,
    a[5],
    [],
    tree.entry(),
    rws=sd_exp_rws(),
  )
  let before = start.then_(tree)
  let run = before.then_(end_)
  let result = @bool.spec_all(thm("sd_token_result"))
  let labels = parts(@basics.strip_forall(tm(f.goal())).1)[8]
  let safe = @kernel.inst_rule(
    @list.List([(labels, a[8])]),
    @bool.prove_hyp(result, run.safe),
  )
  ctx.finish(f, { safe, term: @bool.prove_hyp(result, run.term), })
}

///|
/// In the two successful code paths, the values written at 112 and
/// 116 are the base and extra-bit count. Check those exact arithmetic
/// expressions against the RFC tables for all legal symbols.
fn TokPath::formulas(self : TokPath) -> Unit raise {
  match self {
    Resume(_, _) => raise Failure("unexpected token continuation")
    Result(span, ret) => {
      if ret {
        return
      }
      let phase = sd_tok_number(span.end_.cells[11])
      if phase != 2 && phase != 4 {
        return
      }
      let dist = phase == 4
      let name = if dist { "distance" } else { "length" }
      let field = if dist { "dist" } else { "len" }
      let source = span.end_.regs[if dist { 4 } else { 6 }]
      let params = span.end_.cells[12:14]
        .to_owned()
        .map(x => x.replace_all(old=source, new=word("sym")))
      def(
        "sd_token_" + name,
        "sd_token_\{name}(\{word("sym")}) == (\{word(params[0])},\{word(params[1])})",
      )
      let sym = if dist { "i" } else { "257+i" }
      let limit = if dist { 30 } else { 29 }
      let _ = lemma(
        "sd_token_" + name + "_correct",
        "∀ i : Num, i < \{limit} → sd_token_\{name}(word(\{sym})) == (word(EL(i,\{field}_base)),word(EL(i,\{field}_extra)))",
        seq([
          @tactics.conv_tac(@calc_num.expand_cases_conv),
          rw([
            thm("sd_token_" + name),
            thm(field + "_base"),
            thm(field + "_extra"),
            thm("wasm_bool_zero"),
          ]),
          @tactics.conv_tac(
            @equal.repeatc(
              @equal.changed_conv(
                @equal.thenc(
                  @simp.rewrite_conv(ths([@lists.thm("EL_CONS")])),
                  @calc_num.num_reduce_conv,
                ),
              ),
            ),
          ),
          @tactics.conv_tac(@words.word_reduce_conv),
          rw([thm("wasm_bool_zero")]),
          @tactics.conv_tac(@words.word_reduce_conv),
          rw([]),
        ]),
        kind="theorem",
      )
    }
    Test(_, _, y, n, _) => {
      y.formulas()
      n.formulas()
    }
  }
}

///|
fn TokState::restore_rows(state : TokState) -> Array[@tactics.Tactic] raise {
  if state.phase != 6 || state.cells.length() != 21 {
    return []
  }
  [
    seq([
      sd_witness(["(built : \{bs})"]),
      arw(sd_stars()),
      @tactics.first_assum(t => @tactics.accept_tac(t)),
    ]),
  ]
}

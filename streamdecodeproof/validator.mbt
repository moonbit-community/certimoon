// Compute cut points for the extracted read-only branch tree. These
// expressions are proposed postconditions. The kernel rechecks every
// straight-line slice, call, branch and return against the program list.

///|
let sd_xs = "(xs : \{bs})"

///|
fn sd_cell_value(offset : String) -> String {
  "word(sd_at(\{sd_xs},\{offset}))"
}

///|
fn sd_checked_view(
  regs : Array[String],
  top : Array[String],
) -> @kernel.Term raise {
  let r = region(["pts(val(\{word("p")}),\{sd_xs})"])
  let mem = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => sd_room(\{word("p")},\{sd_xs}) && (\{r})(gs,ms,h)"
  @equal.rhs(
    @kernel.concl(sd_beta()(tm("st(\{values(top)},\{values(regs)},\{mem})"))),
  )
}

///|
priv enum ReadCut {
  Read(Array[@kernel.Term], Array[String], Array[String], String)
  Choose(
    Array[@kernel.Term],
    Array[String],
    String,
    @kernel.Term,
    ReadExpr,
    ReadExpr,
  )
}

///|
priv struct ReadExpr {
  input : Array[String]
  cuts : Array[ReadCut]
  tail : Array[@kernel.Term]
  regs : Array[String]
  value : String
}

///|
priv enum CheckTree {
  Give(ReadExpr, Bool)
  Test(ReadExpr, @kernel.Term, CheckTree, CheckTree)
}

///|
fn sd_arms(op : @kernel.Term, i : Int32) -> Array[@kernel.Term] raise {
  @basics.dest_list(parts(op)[i]).to_array()
}

///|
fn sd_index(op : @kernel.Term) -> Int32 raise {
  @nums.dest_small_numeral(@kernel.rand(op)).to_int()
}

///|
fn sd_word_result(op : @kernel.Term, stack : Array[String]) -> String raise {
  let y = word(stack.pop().unwrap())
  if @logic.head_name(op) == "Testop" {
    return "wasm_bool(\{y} == word(0))"
  }
  let x = word(stack.pop().unwrap())
  if @logic.head_name(op) == "Select" {
    let first = stack.pop().unwrap()
    return "(if \{y} == word(0) { \{x} } else { \{first} })"
  }
  let i = @kernel.rand(@kernel.rand(op))
  let id = @logic.head_name(i)
  if @logic.head_name(op) == "Binop" {
    let name = match id {
      "Shl" => "jshl"
      "Shr" =>
        if @logic.head_name(@kernel.rand(i)) == "S" {
          "jshr"
        } else {
          "jushr"
        }
      _ => id.to_lower()
    }
    return "word_\{name}(\{x},\{y})"
  }
  let test_ = match id {
    "Eq" => "\{x} == \{y}"
    "Ne" => "!(\{x} == \{y})"
    _ => {
      let sign = if @logic.head_name(@kernel.rand(i)) == "S" {
        "i"
      } else {
        "u"
      }
      "word_\{sign}\{id.to_lower()}(\{x},\{y})"
    }
  }
  "wasm_bool(\{test_})"
}

///|
fn sd_read_expr(
  ins : Array[@kernel.Term],
  input : Array[String],
) -> ReadExpr raise {
  let regs = input.copy()
  let stack : Array[String] = []
  let cuts = []
  let mut start = 0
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
        assert_eq(sd_index(op), 10)
        let j = stack.pop().unwrap()
        assert_eq(stack.pop().unwrap(), word("p"))
        let k = @nums.dest_small_numeral(@kernel.rand(tm(word(j)))).to_string()
        cuts.push(Read(ins[start:i].to_owned(), regs.copy(), stack.copy(), k))
        start = i + 1
        stack.push(sd_cell_value(k))
      }
      "If" => {
        let c = word(stack.pop().unwrap())
        assert_true(stack.is_empty())
        let y = sd_read_expr(sd_arms(op, 1), regs)
        let n = sd_read_expr(sd_arms(op, 2), regs)
        assert_eq(y.regs, regs)
        assert_eq(n.regs, regs)
        cuts.push(Choose(ins[start:i].to_owned(), regs.copy(), c, op, y, n))
        start = i + 1
        stack.push("(if \{c} == word(0) { \{n.value} } else { \{y.value} })")
      }
      "Relop" | "Binop" | "Testop" | "Select" =>
        stack.push(sd_word_result(op, stack))
      name => raise Failure("unexpected validator instruction " + name)
    }
  }
  assert_eq(stack.length(), 1)
  { input, cuts, tail: ins[start:].to_owned(), regs, value: stack[0], }
}

///|
fn sd_checks(
  ins : Array[@kernel.Term],
  regs : Array[String],
) -> CheckTree raise {
  for i, op in ins {
    if @logic.head_name(op) == "If" &&
      @logic.head_name(@kernel.rand(parts(op)[0])) == "NONE" {
      assert_true(sd_arms(op, 2).is_empty())
      let cond = sd_read_expr(ins[:i].to_owned(), regs)
      let yes = sd_checks(sd_arms(op, 1), cond.regs)
      let no = sd_checks(ins[i + 1:].to_owned(), cond.regs)
      return Test(cond, op, yes, no)
    }
  }
  let ret = @logic.head_name(ins.last().unwrap()) == "Return"
  let end_ = ins.length() - (if ret { 1 } else { 0 })
  Give(sd_read_expr(ins[:end_].to_owned(), regs), ret)
}

///|
fn CheckTree::result(t : CheckTree) -> String {
  match t {
    Give(e, _) => e.value
    Test(e, _, yes, no) =>
      "(if \{word(e.value)} == word(0) { \{no.result()} } else { \{yes.result()} })"
  }
}

///|
fn sd_check_tree() -> CheckTree raise {
  let regs = [word("p"), sd_cell_value("24"), sd_cell_value("12")] +
    Array::make(decoder_manifest.functions[31].locals.length(), "word(0)")
  sd_checks(
    @basics.dest_list(@equal.rhs(@kernel.concl(thm("sd_valid_code")))).to_array(),
    regs,
  )
}

///|
fn sd_valid_contract(tree : CheckTree) -> Contract raise {
  def("sd_verdict", "sd_verdict(\{sd_xs}) == \{word(tree.result())}")
  let buf = region(["pts(val(\{word("p")}),\{sd_xs})"])
  exact_contract(
    31,
    ["p"],
    ["xs : " + bs, "answer : Word[32]"],
    ["p", sd_cell_value("24"), sd_cell_value("12")],
    ["answer"],
    buf,
    buf,
    req="sd_room(p,xs) && answer == sd_verdict(xs)",
    ensures="sd_room(p,xs)",
  )
}

///|
fn sd_expr_id(serial : Ref[Int32]) -> String {
  serial.val += 1
  "check_expr_\{serial.val}"
}

///|
fn ReadExpr::prove(
  e : ReadExpr,
  ctx : Calls,
  body : @kernel.Term,
  serial : Ref[Int32],
) -> Piece raise {
  let mut from = sd_checked_view(e.input, [])
  let pieces = []
  let mut rules = [thm("st")]
  for cut in e.cuts {
    match cut {
      Read(code, regs, stack, k) => {
        let load = ctx.call(
          body,
          "header_read",
          [word("p"), word("word(\{k})"), sd_xs, "(fp : \{rty})"],
          regs,
          prefix=stack,
        )
        let value = @words.word_reduce_conv(tm("val(\{word("word(\{k})")})"))
        let fits = arith("\{k} + 4 <= 140")
        let before = scalar_piece(
          sd_expr_id(serial),
          body,
          from,
          code,
          load.entry(),
          rws=rules + [value, fits],
        )
        pieces.push(before.then_(load))
        from = load.exit_()
        rules = [thm("st"), value]
      }
      Choose(code, regs, c, op, y, n) => {
        let before = scalar_piece(
          sd_expr_id(serial),
          body,
          from,
          code,
          sd_checked_view(regs, [c]),
          rws=rules,
        )
        let yes = y.prove(ctx, body, serial)
        let no = n.prove(ctx, body, serial)
        let out = sd_checked_view(regs, [
          "(if \{c} == word(0) { \{n.value} } else { \{y.value} })",
        ])
        let gate = branch(op, c, yes, no, out)
        pieces.push(before.then_(gate))
        from = gate.exit_()
        rules = [thm("st")]
      }
    }
  }
  let tail = scalar_piece(
    sd_expr_id(serial),
    body,
    from,
    e.tail,
    sd_checked_view(e.regs, [e.value]),
    rws=rules,
  )
  pieces.rev_fold(init=tail, (rest, p) => p.then_(rest))
}

///|
fn sd_term_pure() -> Unit raise {
  let _ = lemma(
    "sd_term_pure",
    mod_vars +
    "∀ c : Bool, ∀ p : \{@logic.sassn}, ∀ es : List[B_e], ∀ b : Num, " +
    "(c → sl_term(fs,tabs,inst,p,es,b)) → sl_term(fs,tabs,inst," +
    "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => c && p(vs,lc,gs,ms,h),es,b)",
    seq([
      rw(["sl_term", "keep", "lift_pure"].map(thm)),
      @meson.meson_tac(ths([])),
    ]),
  )
}

///|
fn Piece::guarded(self : Piece, c : @kernel.Term) -> Piece raise {
  let a = parts(@kernel.concl(self.safe))
  let b = parts(@kernel.concl(self.term))
  let intro = @bool.ispecl(
    @list.List(a[:5].to_owned() + [c] + a[5:].to_owned()),
    thm("sl_pure_g"),
  )
  let bound = @bool.ispecl(
    @list.List(b[:3].to_owned() + [c] + b[3:].to_owned()),
    thm("sd_term_pure"),
  )
  {
    safe: normal(@bool.mp(intro, @bool.disch(c, self.safe))),
    term: normal(@bool.mp(bound, @bool.disch(c, self.term))),
  }
}

///|
fn CheckTree::expected(tree : CheckTree) -> @kernel.Term raise {
  tm("\{word("answer")} == \{word(tree.result())}")
}

///|
fn CheckTree::prove(
  tree : CheckTree,
  ctx : Calls,
  body : @kernel.Term,
  serial : Ref[Int32],
) -> Piece raise {
  let h = tree.expected()
  match tree {
    Give(e, ret) => {
      let expr = e.prove(ctx, body, serial)
      let a = parts(@kernel.concl(expr.safe))
      let more = if ret {
        [tm("(NIL : List[B_e])"), tm(@logic.sa_false)]
      } else {
        [a[4]]
      }
      let rule = @bool.ispecl(
        @list.List(a[:5].to_owned() + parts(expr.exit_()) + more + [a[8]]),
        thm(if ret { "sl_return_st_g" } else { "sl_nil_st_g" }),
      )
      let need = @basics.dest_imp(@kernel.concl(rule)).0
      let witnesses = if ret {
        sd_witness(["(NIL : List[Value])", values([e.value])])
      } else {
        @tactics.all_tac
      }
      let proof = @tactics.prove(
        @bool.mk_imp(h, need),
        seq([
          @tactics.disch_tac,
          @logic.beta_goal(),
          strip,
          witnesses,
          arw([@lists.thm("APPEND")]),
        ]),
      )
      let safe = @bool.mp(rule, @bool.undisch(proof))
      expr.then_({ safe, term: @logic.term_of_bound(module_ok(), safe), })
    }
    Test(e, op, y, n) => {
      let cond = e.prove(ctx, body, serial)
      let yes = y.prove(ctx, body, serial)
      let no = n.prove(ctx, body, serial).guarded(n.expected())
      let positive = tm("!(\{word(e.value)} == word(0))")
      let choose = @tactics.prove(
        @bool.mk_imp(h, @bool.mk_imp(positive, y.expected())),
        seq([@tactics.disch_tac, @tactics.disch_tac, arw([])]),
      )
      let evidence = @bool.undisch(@bool.undisch(choose))
      let arm = Piece::{
        safe: @bool.prove_hyp(evidence, yes.safe),
        term: @bool.prove_hyp(evidence, yes.term),
      }
      let plain = sd_checked_view(e.regs, [])
      let empty = scalar_piece(sd_expr_id(serial), body, plain, [], plain, rws=[
        thm("st"),
      ])
      let test_ = branch(op, e.value, arm, empty, no.entry(), hyp=h)
      cond.then_(test_).then_(no)
    }
  }
}

///|
fn valid_body(ctx : Calls, f : Contract, tree : CheckTree) -> @kernel.Thm raise {
  let body = arbitrary_labels(tm(f.goal()))
  let a = parts(@basics.strip_forall(body).1)
  let steps = tree.prove(ctx, body, Ref::{ val: 0, }).guarded(tree.expected())
  let start = scalar_piece("valid_input", body, a[5], [], steps.entry(), rws=[
    thm("st"),
    thm("sd_verdict"),
  ])
  let run = start.then_(steps)
  let labels = parts(@basics.strip_forall(tm(f.goal())).1)[8]
  let safe = @kernel.inst_rule(@list.List([(labels, a[8])]), run.safe)
  ctx.finish(f, { ..run, safe, })
}

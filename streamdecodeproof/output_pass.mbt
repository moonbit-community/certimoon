// The output paths borrow only the cells they actually access. All
// other bytes (including the Huffman tables) stay in the caller's frame.
// Keep the comparisons in the same order as the three Wasm selects.

///|
fn sd_min_word(x : String, y : String) -> String {
  "sd_min32(\{word(x)},\{word(y)})"
}

///|
fn sd_copy_size(stored : Bool) -> String {
  let left = word("c80")
  let space = "word_sub(\{word("cap")},\{word("c4")})"
  if !stored {
    return sd_min_word(left, space)
  }
  let have = "word_sub(\{word("n")},\{word("c0")})"
  let room = "word_sub(\{word("word(32768)")},\{word("c60")})"
  sd_min_word(sd_min_word(sd_min_word(left, have), space), room)
}

///|
fn sd_min_rules() -> Unit raise {
  def(
    "sd_min32",
    "sd_min32(\{word("x")},\{word("y")}) == (if wasm_bool(word_ilt(x,y)) == word(0) { y } else { x })",
  )
  let _ = lemma(
    "sd_min32_val",
    "∀ x : Word[32], ∀ y : Word[32], val(x) < 2147483648 && val(y) < 2147483648 → " +
    "val(sd_min32(x,y)) == (if val(x) < val(y) { val(x) } else { val(y) })",
    seq([
      strip,
      sd_fact("sd_ival_word", ["val(\{word("x")})"], arw([])),
      sd_fact("sd_ival_word", ["val(\{word("y")})"], arw([])),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("WORD_VAL")]))),
      arw([
        thm("sd_min32"),
        thm("wasm_bool_zero"),
        @words.thm("WORD_ILT"),
        @int.thm("INT_OF_NUM_LT"),
      ]),
      @class.cond_cases_tac,
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_min32_positive",
    "∀ x : Word[32], ∀ y : Word[32], 0 < val(x) && val(x) < 2147483648 && 0 < val(y) && val(y) < 2147483648 → " +
    "0 < val(sd_min32(x,y)) && val(sd_min32(x,y)) <= val(x) && val(sd_min32(x,y)) <= val(y)",
    seq([
      strip,
      @simp.asm_simp_tac(ths([thm("sd_min32_val")])),
      @class.cond_cases_tac,
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_pass_context(extras : Array[String]) -> @kernel.Term raise {
  sd_entry_context(
    exact_contract(
      13,
      sd_body_regs + sd_dispatch_locals(),
      extras,
      sd_body_regs,
      [],
      "fp",
      "fp",
    ),
  )
}

///|
fn sd_output_offsets(stored : Bool, literal : Bool) -> Array[Int32] {
  [0, 4, 40, 56, 60] +
  (if stored { [16, 80] } else if literal { [108, 112] } else { [80, 84] })
}

///|
priv struct OutputPath {
  name : String
  body : @kernel.Term
  regs : Array[String]
  fields : Map[Int32, String]
  stores : Array[String]
  guard_ : String
  mut serial : Int32
}

///|
fn OutputPath::memory(
  self : OutputPath,
  omit~ : Array[Int32] = [],
  skip~ : Array[Int32] = [],
) -> String {
  let cells = []
  for k, x in self.fields {
    if !omit.contains(k) {
      cells.push(put_cell(k, x))
    }
  }
  for i, cell in self.stores {
    if !skip.contains(i) {
      cells.push(cell)
    }
  }
  sd_keep_frame(self.guard_, cells)
}

///|
fn OutputPath::scalar(
  self : OutputPath,
  from : @kernel.Term,
  ins : Array[@kernel.Term],
  to : @kernel.Term,
) -> Piece raise {
  self.serial += 1
  scalar_piece(
    self.name + "_\{self.serial}",
    self.body,
    from,
    ins,
    to,
    rws=sd_exp_rws() + [@equal.gsym(thm("sd_min32"))],
  )
}

///|
/// Instantiate the original Call, then update just the borrowed
/// components of the next cut point.
fn OutputPath::invoke(
  self : OutputPath,
  ctx : Calls,
  index : Int32,
  stack : Array[String],
) -> Piece raise {
  let argc = decoder_manifest.functions[index].params.length()
  let start = stack.length() - argc
  let args = stack[start:].to_owned().map(word)
  let prefix = stack[:start].to_owned()
  for _ in 0..<argc {
    ignore(stack.pop())
  }
  let call = (name : String, extra : Array[String]) => {
    ctx.call(self.body, name, args + extra, self.regs, prefix~)
  }
  match index {
    9 | 26 => {
      let off = sd_tok_number(args[1])
      let old = self.fields[off]
      let fr = self.memory(omit=[off])
      if index == 9 {
        stack.push(old)
        call("read", [old, fr])
      } else {
        self.fields[off] = args[2]
        call("put_entry", [old, fr])
      }
    }
    17 => {
      let last = self.fields[16]
      stack.push("if \{last} == word(1) { word(10) } else { word(2) }")
      call("end_block", [last, self.memory(omit=[16])])
    }
    18 => {
      let before = sd_adv_offsets.map(k => self.fields[k])
      let fr = self.memory(omit=sd_adv_offsets)
      for i, k in sd_adv_offsets {
        self.fields[k] = word(
          sd_adv_word(i)
          .replace_all(old=word(sd_adv_names[i]), new=before[i])
          .replace_all(old=word("n"), new=args[1]),
        )
      }
      call("advance", before + [fr])
    }
    23 => {
      let ring = "(ring : \{bs})"
      let buf = "(buf : \{bs})"
      let result = "sd_emit_run(val(\{args[6]}),\{args[2:6].to_owned().join(",")},\{ring},\{buf})"
      let fr = self.memory(skip=[0, 1])
      self.stores[0] = "pts(val(\{sd_ring_base}),FST(\{result}))"
      self.stores[1] = "pts(val(\{word("dst")}),SND(\{result}))"
      call("emit_entry", [ring, buf, fr])
    }
    24 => {
      let j = if @basics.aconv(tm(args[0]), tm(word("dst"))) { 0 } else { 1 }
      let old = "(old\{j} : \{bs})"
      let data = "(data : \{bs})"
      let fr = self.memory(skip=[j, 2])
      self.stores[j] = "pts(val(word_add(\{args[0]},\{args[1]})),\{data})"
      call("copy_entry", [old, data, fr])
    }
    _ => raise Failure("unexpected output call \{index}")
  }
}

///|
fn OutputPath::span(
  self : OutputPath,
  ctx : Calls,
  ins : Array[@kernel.Term],
) -> (Piece, Array[String]) raise {
  let stack = []
  let mut from = sd_exp_view(self.regs, [], self.memory())
  let pieces = []
  let mut start = 0
  for i, op in ins {
    match @logic.head_name(op) {
      "Local_get" => stack.push(self.regs[sd_index(op)])
      "Local_set" => self.regs[sd_index(op)] = stack.pop().unwrap()
      "Local_tee" => self.regs[sd_index(op)] = stack[stack.length() - 1]
      "EConstNum" =>
        stack.push(
          "word(" +
          @nums.dest_small_numeral(@kernel.rand(@kernel.rand(@kernel.rand(op)))).to_string() +
          ")",
        )
      "Call" => {
        let call = self.invoke(ctx, sd_index(op), stack)
        let piece = self.scalar(from, ins[start:i].to_owned(), call.entry())
        pieces.push(piece.then_(call))
        from = call.exit_()
        start = i + 1
      }
      "Relop" | "Binop" | "Testop" | "Select" => {
        let expr = sd_word_result(op, stack)
        stack.push(expr)
      }
      tag => raise Failure("unexpected output instruction " + tag)
    }
  }
  let end_ = sd_exp_view(self.regs, stack, self.memory())
  let tail = self.scalar(from, ins[start:].to_owned(), end_)
  (pieces.rev_fold(init=tail, (q, p) => p.then_(q)), stack)
}

///|
fn sd_output_path(ctx : Calls, stored : Bool, literal : Bool) -> Unit raise {
  let offsets = sd_output_offsets(stored, literal)
  let fields = Map([])
  for k in offsets {
    fields[k] = word("c\{k}")
  }
  let name = if stored {
    "stored_copy"
  } else if literal {
    "literal_emit"
  } else {
    "match_emit"
  }
  let size = if literal { word("word(1)") } else { sd_copy_size(stored) }
  let d = "word_add(\{word("off")},\{fields[4]})"
  let s = "word_add(\{word("i")},\{fields[0]})"
  let stores = []
  let extra = offsets.map(k => "c\{k} : Word[32]")
  let limits = []
  if stored {
    let pos = "word_sub(\{fields[60]},word(4294959104))"
    for
      (v, base, delta) in [
        ("old0", "dst", d),
        ("old1", "p", pos),
        ("data", "src", s),
      ] {
      let addr = "val(word_add(\{word(base)},\{delta}))"
      stores.push("pts(\{addr},(\{v} : \{bs}))")
      extra.push(v + " : " + bs)
      limits.push(
        "LENGTH((\{v} : \{bs})) == val(\{size}) && \{addr}+val(\{size}) <= 4294967296 && \{addr}+val(\{size}) <= ms",
      )
    }
  } else {
    extra.push("ring : " + bs)
    extra.push("buf : " + bs)
    stores.push("pts(val(\{sd_ring_base}),(ring : \{bs}))")
    stores.push("pts(val(\{word("dst")}),(buf : \{bs}))")
    limits.push(
      sd_emit_limits("(ring : \{bs})", "(buf : \{bs})", d, fields[60], size),
    )
  }
  let regs = sd_dispatch_regs()
  regs[11] = fields[4]
  regs[12] = fields[0]
  regs[15] = fields[60]
  let path : OutputPath = {
    name,
    body: sd_pass_context(extra),
    regs,
    fields,
    stores,
    guard_: limits.join(" && "),
    serial: 0,
  }
  let initial = OutputPath::{
    ..path,
    fields: fields.copy(),
    stores: stores.copy(),
    regs: sd_dispatch_regs(),
    serial: 100,
  }
  let top = sd_pass_code()[23]
  let other = sd_arms(top, 2)
  let pending = sd_arms(other[4], 1)
  let arm = if stored {
    sd_arms(top, 1)[8:].to_owned()
  } else {
    sd_arms(pending[7], if literal { 2 } else { 1 })
  }
  let stop = if stored { arm.length() - 1 } else { arm.length() }
  let (run, stack) = path.span(ctx, arm[:stop].to_owned())
  if stored {
    let op = arm[stop]
    let (yes, _) = path.span(ctx, sd_arms(op, 1))
    regs[10] = word("r10")
    let (no, _) = path.span(ctx, sd_arms(op, 2))
    let last = fields[16]
    regs[10] = "if \{word(stack[0])} == word(0) { \{word("r10")} } else if \{last} == word(1) { word(10) } else { word(2) }"
    let gate = branch(
      op,
      stack[0],
      yes,
      no,
      sd_exp_view(regs, [], path.memory()),
    )
    let effect = run.then_(gate)
    sd_fragment_total("sd_" + name + "_total", effect)
    initial.output_pass(ctx, stored, literal, effect)
  } else {
    assert_true(stack.is_empty())
    sd_fragment_total("sd_" + name + "_total", run)
    initial.output_pass(ctx, stored, literal, run)
  }
}

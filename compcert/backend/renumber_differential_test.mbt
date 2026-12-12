// The generated MoonBit result and HOL compute are compared as entire
// RTL functions. Fixtures use all ten RTL instruction constructors.
// The serializer checks the operands and result fields of each instruction
// before spelling it as a HOL term.

///|
priv enum TestInstruction {
  Nop(Int32)
  Op(Int32)
  Load(Int32)
  Store(Int32)
  Call(Int32)
  Tail
  Builtin(Int32)
  Branch(Int32, Int32)
  Jump(Array[Int32])
  Return
}

///|
fn pos(n : Int32) -> @extracted.Positive {
  if n == 1 {
    XH
  } else if n % 2 == 0 {
    XO(pos(n / 2))
  } else {
    XI(pos(n / 2))
  }
}

///|
fn pos_value(p : @extracted.Positive) -> Int32 {
  match p {
    XH => 1
    XO(x) => 2 * pos_value(x)
    XI(x) => 2 * pos_value(x) + 1
  }
}

///|
fn pos_term(p : @extracted.Positive) -> String {
  match p {
    XH => "XH"
    XO(x) => "XO(" + pos_term(x) + ")"
    XI(x) => "XI(" + pos_term(x) + ")"
  }
}

///|
fn pos_list(s : @list.List[@extracted.Positive]) -> String {
  "[" + s.iter().map(pos_term).collect().join(", ") + "]"
}

///|
fn test_sig() -> @extracted.Signature {
  Mksignature(@list.List([]), Xint, Mkcallconv(None, false, false))
}

///|
let test_sig_term = "Mksignature(NIL, Xint, Mkcallconv(NONE, F, F))"

///|
fn variadic_sig() -> @extracted.Signature {
  Mksignature(
    @list.List([Xlong, Xptr]),
    Xvoid,
    Mkcallconv(Some(2N), false, true),
  )
}

///|
fn test_instruction(i : TestInstruction) -> @extracted.Rtl_instruction {
  let args = @list.List([pos(3)])
  let reg = pos(7)
  let ros : @extracted.Sum[@extracted.Positive, @extracted.Positive] = INR(
    pos(9),
  )
  match i {
    Nop(s) => Inop(pos(s))
    Op(s) => Iop(Omove, args, reg, pos(s))
    Load(s) => Iload(Mint32, Ainstack(0UL), args, reg, pos(s))
    Store(s) => Istore(Mint32, Aindexed(4UL), args, reg, pos(s))
    Call(s) => Icall(test_sig(), ros, args, reg, pos(s))
    Tail => Itailcall(test_sig(), ros, args)
    Builtin(s) => Ibuiltin(EF_malloc, @list.List([]), BR_none, pos(s))
    Branch(t, f) => Icond(Ccomp(Ceq), args, pos(t), pos(f))
    Jump(tbl) => Ijumptable(reg, @list.List(tbl.map(pos)))
    Return => Ireturn(Some(reg))
  }
}

///|
fn instruction_term(i : @extracted.Rtl_instruction) -> String raise {
  let shape : TestInstruction = match i {
    Inop(s) => Nop(pos_value(s))
    Iop(_, _, _, s) => Op(pos_value(s))
    Iload(_, _, _, _, s) => Load(pos_value(s))
    Istore(_, _, _, _, s) => Store(pos_value(s))
    Icall(_, _, _, _, s) => Call(pos_value(s))
    Itailcall(_, _, _) => Tail
    Ibuiltin(_, _, _, s) => Builtin(pos_value(s))
    Icond(_, _, t, f) => Branch(pos_value(t), pos_value(f))
    Ijumptable(_, tbl) => Jump(tbl.to_array().map(pos_value))
    Ireturn(_) => Return
  }
  if test_instruction(shape) != i {
    raise Failure("Renumber changed an instruction operand")
  }
  let p = (n : Int32) => pos_term(pos(n))
  let args = "[" + p(3) + "]"
  let reg = p(7)
  let ros = "INR(" + p(9) + ")"
  match shape {
    Nop(s) => "Inop(\{p(s)})"
    Op(s) => "Iop(Omove, \{args}, \{reg}, \{p(s)})"
    Load(s) => "Iload(Mint32, Ainstack(word(0)), \{args}, \{reg}, \{p(s)})"
    Store(s) => "Istore(Mint32, Aindexed(word(4)), \{args}, \{reg}, \{p(s)})"
    Call(s) => "Icall(\{test_sig_term}, \{ros}, \{args}, \{reg}, \{p(s)})"
    Tail => "Itailcall(\{test_sig_term}, \{ros}, \{args})"
    Builtin(s) => "Ibuiltin(EF_malloc, NIL, BR_none, \{p(s)})"
    Branch(t, f) => "Icond(Ccomp(Ceq), \{args}, \{p(t)}, \{p(f)})"
    Jump(tbl) => "Ijumptable(\{reg}, \{pos_list(@list.List(tbl.map(pos)))})"
    Return => "Ireturn(SOME(\{reg}))"
  }
}

///|
fn code1_term(t : @extracted.Tree1[@extracted.Rtl_instruction]) -> String raise {
  match t {
    Node001(r) => "Node001(\{code1_term(r)})"
    Node010(i) => "Node010(\{instruction_term(i)})"
    Node011(i, r) => "Node011(\{instruction_term(i)}, \{code1_term(r)})"
    Node100(l) => "Node100(\{code1_term(l)})"
    Node101(l, r) => "Node101(\{code1_term(l)}, \{code1_term(r)})"
    Node110(l, i) => "Node110(\{code1_term(l)}, \{instruction_term(i)})"
    Node111(l, i, r) =>
      "Node111(\{code1_term(l)}, \{instruction_term(i)}, \{code1_term(r)})"
  }
}

///|
fn function_term(f : @extracted.Rtl_function) -> String raise {
  let Mkfunction(sg, params, size, code, entry) = f
  let signature = if sg == test_sig() {
    test_sig_term
  } else if sg == variadic_sig() {
    "Mksignature([Xlong, Xptr], Xvoid, Mkcallconv(SOME(int_of_num(2)), F, T))"
  } else {
    raise Failure("Renumber produced an unexpected signature")
  }
  let tree = match code {
    Empty => "Empty"
    Nodes(m) => "Nodes(" + code1_term(m) + ")"
  }
  "Mkfunction(\{signature}, \{pos_list(params)}, int_of_num(\{size}), \{tree}, \{pos_term(entry)})"
}

///|
/// Materialize the constructor spine that HOL compute uses for matching.
/// Subterms under a lambda are values until a beta redex exposes them.
fn compute_value(t : @kernel.Term) -> @compute.Fterm[@compute.Db] {
  let (head, args) = @basics.strip_comb(t)
  if head is Const(_, _) {
    let fields = args.rev_map(arg => (arg, compute_value(arg)))
    @compute.Fterm::Const({ head, args: fields, rws: End_db, skip: None, })
  } else {
    Neutr
  }
}

///|
/// Reduce a single HOL computation redex. A separate traversal avoids
/// growing the Wasm stack with each call in a recursive computation.
fn compute_redex(cs : @compute.Compset) -> @equal.Conv {
  let lookup = @compute.assoc_clause(cs)
  let root = (t : @kernel.Term) => {
    let (head, args) = @basics.strip_comb(t)
    let name = match head {
      Const(name, _) => name
      _ => return @equal.beta_conv(t)
    }
    let (db, skip) = lookup(name).val
    let mut rws = db
    for _ in args {
      match rws {
        Need_arg(next) => rws = next
        _ => raise Failure("not a saturated compute rule")
      }
    }
    if !(rws is Try(_)) {
      raise Failure("no compute rule")
    }
    let fields = args.rev_map(arg => (arg, compute_value(arg)))
    let (changed, (proof, _)) = @compute.reduce_cst(
      (@kernel.refl(t), { head, args: fields, rws, skip, }),
    )
    if !changed {
      raise Failure("no matching compute rule")
    }
    proof
  }
  @equal.changed_conv(root)
}

///|
fn renumber_test_eval(rules : Array[@kernel.Thm]) -> @equal.Conv raise {
  let cs = @compute.bool_compset(())
  @compute.add_thms(@list.List(rules), cs)
  for name in ["+", "*", "<"] {
    @compute.add_conv(
      (@kernel.mk_const(name, @list.List([])), 2L, @calc_num.num_red_conv),
      cs,
    )
  }
  @compute.set_skip(cs, @kernel.mk_const("NUMERAL", @list.List([])), None)
  @equal.top_depth_conv(compute_redex(cs))
}

///|
test "extracted Renumber agrees with HOL compute on ten complete RTL functions" {
  let eval = renumber_test_eval(renumber_extraction().rules)
  let cases : Array[(Int32, Array[(Int32, TestInstruction)])] = [
    (1, []),
    (1, [(1, Return)]),
    (5, [(5, Nop(7)), (7, Op(2)), (2, Return)]),
    (1, [(1, Nop(1))]),
    (1, [(1, Nop(3)), (3, Nop(1)), (2, Return)]),
    (2, [(2, Branch(5, 3)), (3, Nop(4)), (5, Nop(4)), (4, Return)]),
    (1, [(1, Jump([5, 3, 5, 2])), (2, Return), (3, Nop(5)), (5, Return)]),
    (1, [(1, Call(2)), (2, Branch(1, 3)), (3, Tail)]),
    (3, [(3, Load(2)), (2, Store(6)), (6, Builtin(4)), (4, Return)]),
    (7, [(7, Jump([9, 3])), (3, Jump([])), (11, Nop(11))]),
  ]
  for i, item in cases {
    let (entry, rows) = item
    let mut code : @extracted.Tree[@extracted.Rtl_instruction] = Empty
    for (node, instruction) in rows {
      code = @extracted.ptree_set(
        pos(node),
        test_instruction(instruction),
        code,
      )
    }
    let args = if i % 2 == 0 {
      @list.List([pos(7), pos(3)])
    } else {
      @list.List([])
    }
    let f : @extracted.Rtl_function = Mkfunction(
      if i % 3 == 0 {
        variadic_sig()
      } else {
        test_sig()
      },
      args,
      BigInt::from_int(i * 8),
      code,
      pos(entry),
    )
    let source = @common.tm(
      "renumber_transf_function(" + function_term(f) + ")",
    )
    let expected = @common.tm(
      function_term(@extracted.renumber_transf_function(f)),
    )
    let computed = eval(source)
    if !@kernel.hyp(computed).is_empty() {
      raise Failure("HOL computation retained an assumption")
    }
    let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(computed))
    if !@basics.aconv(lhs, source) || !@basics.aconv(rhs, expected) {
      raise Failure(
        "case " +
        i.to_string() +
        ": HOL computed " +
        @common.show(rhs) +
        ", extracted MoonBit returned " +
        @common.show(expected),
      )
    }
  }
}

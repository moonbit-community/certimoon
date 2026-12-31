///|
using @quote {q, elab_term}

// A ground conversion for the reference equations. Evaluate arguments
// once, skip dead branches and memoize shared subproofs (in particular
// canonical counts and first codes). The cache holds kernel equalities.

///|
fn decoder_conv() -> @equal.Conv raise {
  let defs = [
    "APPEND", "REVERSE", "REPLICATE", "LENGTH", "EL", "HD", "TL", "LAST", "FILTER",
    "ALL", "list_of_seq", "NOT_CONS_NIL",
  ].map(@lists.thm)
  defs.push(@pair.thm("FST"))
  defs.push(@pair.thm("SND"))
  for name in ["crc32", "crc_upd", "crc_byte", "crc_bits", "crc_bit"] {
    defs.push(@logic.thm(name))
  }
  let bytes = @equal.changed_conv(@wasm.compute_conv([]))
  let word = @equal.changed_conv(@words.word_reduce_conv)
  for name in @compressspec.names() {
    let th = @logic.thm(name)
    let first = @basics.conjuncts(@kernel.concl(th)).head().unwrap()
    let body = @basics.strip_forall(first).1
    if @basics.is_eq(body) && @logic.head_name(@equal.lhs(body)) == name {
      defs.push(th)
    }
  }
  // Expose one SUC for exactly the argument on which a definition recurs.
  let suc : Map[String, @equal.Conv] = Map([])
  for th in defs {
    for clause in @bool.conjuncts_rule(th) {
      let body = @basics.strip_forall(@kernel.concl(clause)).1
      if !@basics.is_eq(body) {
        continue
      }
      let (c, args) = @basics.strip_comb(@equal.lhs(body))
      for i, a in args.to_array() {
        if @logic.head_name(a) != "SUC" {
          continue
        }
        let mut conv = @equal.rand_conv(@calc_num.num_conv)
        for _ in (i + 1)..<args.length() {
          conv = @equal.rator_conv(conv)
        }
        suc[@logic.head_name(c)] = @equal.thenc(conv, @simp.rewr_conv(clause))
      }
    }
  }
  let root = @simp.gen_rewrite_conv(
    c => c,
    @list.List(
      defs +
      [
        @class.thm("COND_CLAUSES"),
        @class.thm("NOT_CLAUSES"),
        @theorems.thm("AND_CLAUSES"),
        @theorems.thm("OR_CLAUSES"),
        @theorems.thm("EQ_CLAUSES"),
        @theorems.thm("REFL_CLAUSE"),
      ],
    ),
  )
  let nums : Map[String, @equal.Conv] = Map([])
  for (pat, conv) in @calc_num.num_red_conv_list() {
    nums[@logic.head_name(pat)] = conv
  }
  let rhs = (th : @kernel.Thm) => @equal.rhs(@kernel.concl(th))
  let reverse = reverse_bytes_conv()
  let memo : Map[(@kernel.Term, Int32), @kernel.Thm] = Map([])
  // The kernel hashes a bounded prefix of a term. Length distinguishes
  // suffixes of long runs of the same byte or code width.
  fn key(t : @kernel.Term) -> (@kernel.Term, Int32) {
    let mut len = 0
    let mut head = t
    while head is Comb(f, x) {
      let mut tail = x
      while tail is Comb(Comb(Const("CONS", _), _), rest) {
        len += 1
        tail = rest
      }
      head = f
    }
    (t, len)
  }
  fn eval(t : @kernel.Term) -> @kernel.Thm raise {
    if @nums.is_numeral(t) || t is Abs(_, _) || t is Var(_, _) {
      return @kernel.refl(t)
    }
    if memo.get(key(t)) is Some(th) {
      return th
    }
    let (c, args) = @basics.strip_comb(t)
    let name = @logic.head_name(c)
    let mut evaluated = @kernel.refl(c)
    for i, arg in args.to_array() {
      // gzip_checked rejects a failed header before inspecting the
      // FHCRC span. Delay that argument until the flags byte is in range.
      if (name == "gzip_checked" && i == 3) ||
        (i > 0 && (name == "COND" || @basics.is_conj(t) || @basics.is_disj(t))) {
        evaluated = @equal.ap_thm(evaluated, arg)
      } else {
        evaluated = @kernel.mk_comb_rule(evaluated, eval(arg))
      }
    }
    let cur = rhs(evaluated)
    let next = if memo.get(key(cur)) is Some(th) {
      th
    } else if name == "REVERSE" {
      reverse(cur)
    } else if [
        "word", "CONS", "NIL", ",", "SOME", "NONE", "T", "F", "ZState", "Header",
        "Tokens", "Ok", "OutputFull", "Invalid", "UnsupportedDictionary", "Exhausted",
        "Next", "Halt", "NeedDictionary", "WrongDictionary", "ChecksumMismatch",
      ].contains(name) {
      @kernel.refl(cur)
    } else {
      let conv = if c is Abs(_, _) {
        @equal.once_depth_conv(@equal.beta_conv)
      } else if ["deserialise_i32", "take", "drop"].contains(name) {
        bytes
      } else if name.has_prefix("word_") ||
        name == "bit" ||
        (@basics.is_eq(cur) && @logic.head_name(@equal.lhs(cur)) == "word") {
        word
      } else if name == "val" {
        @words.word_val_conv
      } else if suc.get(name) is Some(f) {
        @equal.orelsec(f, root)
      } else if nums.get(name) is Some(f) {
        @equal.orelsec(f, root)
      } else {
        root
      }
      let one = conv(cur) catch {
        e =>
          raise Failure(
            "evaluation stalled at " + @logic.show(cur) + ": " + e.to_string(),
          )
      }
      @kernel.trans(one, eval(rhs(one)))
    }
    let answer = @kernel.trans(evaluated, next)
    memo[key(cur)] = next
    memo[key(t)] = answer
    memo[key(rhs(answer))] = @kernel.refl(rhs(answer))
    answer
  }
  eval
}

///|
/// REVERSE recurses by snoc. Rotate a CONS onto an accumulator instead,
/// avoiding a quadratic number of individual APPEND rewrites.
fn reverse_bytes_conv() -> @equal.Conv raise {
  let start = @tactics.prove(
    elab_term(
      q("∀ xs : List[Word[8]], REVERSE(xs) == APPEND(REVERSE(xs), NIL)"),
    ),
    @simp.rewrite_tac(@list.List([@lists.thm("APPEND_NIL")])),
  )
  let shift = @tactics.prove(
    elab_term(
      q(
        (
          #|∀ x : Word[8], ∀ xs : List[Word[8]], ∀ ys : List[Word[8]],
          #|  APPEND(REVERSE(CONS(x, xs)), ys) == APPEND(REVERSE(xs), CONS(x, ys))
        ),
      ),
    ),
    @simp.rewrite_tac(
      @list.List([
        @lists.thm("REVERSE"),
        @equal.gsym(@lists.thm("APPEND_ASSOC")),
        @lists.thm("APPEND"),
      ]),
    ),
  )
  let stop = @tactics.prove(
    elab_term(
      q(
        "∀ ys : List[Word[8]], APPEND(REVERSE((NIL : List[Word[8]])), ys) == ys",
      ),
    ),
    @simp.rewrite_tac(@list.List([@lists.thm("REVERSE"), @lists.thm("APPEND")])),
  )
  @equal.thenc(
    @simp.rewr_conv(start),
    @equal.thenc(@equal.repeatc(@simp.rewr_conv(shift)), @simp.rewr_conv(stop)),
  )
}

///|
fn bytes_term(xs : @list.List[Byte]) -> @kernel.Term raise {
  let word = elab_term(q("(word : (Num) -> Word[8])"))
  let ty = @quote.elab_type(@quote.qty("Word[8]"))
  @lists.mk_list(
    xs.map(x => @kernel.mk_comb(word, @nums.mk_small_numeral(x.to_int64()))),
    ty,
  )
}

///|
fn check_ground(
  conv : @equal.Conv,
  expr : @kernel.Term,
  value : @kernel.Term,
) -> Unit raise {
  let th = conv(expr)
  let (original, actual) = @kernel.dest_eq(@kernel.concl(th))
  assert_true(@kernel.hyp(th).is_empty())
  assert_true(@basics.aconv(original, expr))
  if !@basics.aconv(actual, value) {
    fail(
      @logic.show(expr) +
      " evaluated to " +
      @logic.show(actual) +
      ", expected " +
      @logic.show(value),
    )
  }
}

///|
fn apply_q(
  head : @quote.Quote,
  args : Array[@kernel.Term],
) -> @kernel.Term raise {
  @basics.list_mk_comb(elab_term(head), @list.List(args))
}

///|
fn num_term(n : Int32) -> @kernel.Term raise {
  @nums.mk_small_numeral(n.to_int64())
}

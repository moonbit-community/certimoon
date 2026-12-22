// Concrete memories use a balanced tree of APPENDs. Each access proves
// an ordinary reduce step on the entire store using a split at the
// requested address. There are no assumptions about untouched bytes.

///|
fn witness_instance(closure : ZlibClosure) -> String {
  // The store has only the closure. The instance maps original Wasm
  // indices to the corresponding store slots, including any holes.
  let indices = []
  for f in closure.functions {
    while indices.length() <= f.index {
      indices.push("0")
    }
    indices[f.index] = f.ordinal.to_string()
  }
  "Inst(NIL,\{hol_list(indices)},NIL,[0],NIL,NIL,NIL)"
}

///|
let witness_inst : String = witness_instance(zlib_manifest)

///|
fn slice_facts() -> Array[@kernel.Thm] raise {
  let l = @lists.thm
  let a = @arith.thm
  let lists = "∀ pre : \{bs}, ∀ mid : \{bs}, ∀ post : \{bs}, "
  let split = @tactics.prove(
    tm(
      lists +
      "take(LENGTH(pre),APPEND(pre,post)) == pre && drop(LENGTH(pre),APPEND(pre,post)) == post && drop(LENGTH(pre)+LENGTH(mid),APPEND(pre,APPEND(mid,post))) == drop(LENGTH(mid),APPEND(mid,post))",
    ),
    seq([
      @lists.list_induct_tac,
      arw([
        l("LENGTH"),
        l("APPEND"),
        @wasm.thm("take"),
        @wasm.thm("drop"),
        a("ADD_CLAUSES"),
      ]),
    ]),
  )
  let m = "(Limit_t(0,NONE),APPEND(pre,APPEND(mid,post)))"
  let vars = lists +
    "∀ addr : Num, ∀ off : Num, ∀ len : Num, ∀ data : \{bs}, ∀ out : \{bs}, "
  let req = "addr+off == LENGTH(pre) && len == LENGTH(mid)"
  let data = "bytes_takefill(zero_byte,len,data)"
  let read = "load(\{m},addr,off,len) == SOME(mid)"
  let write = "store(\{m},addr,off,data,len) == SOME((Limit_t(0,NONE),APPEND(pre,APPEND(out,post))))"
  let facts = []
  for
    cond in [
      "\{req} → \{read}",
      "\{req} && \{data} == out && LENGTH(out) == LENGTH(mid) → \{write}",
    ] {
    let proof = @tactics.prove(
      tm(vars + cond),
      seq([
        strip(),
        have(
          "LENGTH((pre : \{bs}))+LENGTH((mid : \{bs})) <= LENGTH(pre)+(LENGTH(mid)+LENGTH((post : \{bs})))",
          @int.arith_tac,
        ),
        @logic.subst_only("len"),
        arw(
          [split, l("LENGTH_APPEND"), @pair.thm("FST"), @pair.thm("SND")] +
          ["load", "store", "mem_length", "read_bytes", "write_bytes"].map(
            @wasm.thm,
          ),
        ),
      ]),
    )
    facts.push(proof)
  }
  facts
}

///|
fn subst_named(
  th : @kernel.Thm,
  args : Map[String, @kernel.Term],
) -> @kernel.Thm raise {
  let pairs = []
  for v in @kernel.frees(@kernel.concl(th)) {
    if v is Var(name, _) && args.get(name) is Some(t) {
      pairs.push((t, v))
    }
  }
  @kernel.inst_rule(@list.List(pairs), th)
}

///|
fn access_proof(
  facts : Array[@kernel.Thm],
  write : Bool,
  packed : Bool,
  vector~ : Bool = false,
) -> @kernel.Thm raise {
  let l = @lists.thm
  let op = if vector { 20 } else { 12 + (if packed { 2 } else { 0 }) + (if write { 4 } else { 0 }) }
  let rules = @bool.conjuncts_rule(@wasm.thm("reduce_rules")).to_array()
  let pre = "(pre : \{bs})"
  let mid = "(mid : \{bs})"
  let post = "(post : \{bs})"
  let out = "(out : \{bs})"
  let mem = (x : String) => {
    "(Limit_t(0,NONE),APPEND(\{pre},APPEND(\{x},\{post})))"
  }
  let m = mem(mid)
  let s = "Wstore((fs : List[Cl]),NIL,[\{m}],NIL,NIL,NIL)"
  let f = "Wframe((ls : List[Value]),\{witness_inst})"
  let args = {
    "s": tm(s),
    "f": tm(f),
    "j": tm("0"),
    "m": tm(m),
    "t": tm("T_i32"),
    "mem'": tm(mem(out)),
    "v": tm("ConstInt32((v : Word[32]))"),
    "bs": tm(if packed { "sign_extend(U,4,\{mid})" } else { mid }),
    "sx": tm("U"),
    "tp": tm("Tp_i8"),
    "lv": tm("Load_128"),
  }
  let raw = subst_named(@bool.spec_all(rules[op]), args)
  let (req, _) = @basics.dest_imp(@kernel.concl(raw))
  let addr = "val((k : Word[32]))"
  let len = if vector { "16" } else if packed { "1" } else { "4" }
  let data = "serialise_i32((v : Word[32]))"
  let values = [pre, mid, post, addr, "(off : Num)", len, data, out]
  let fact = specialize(facts[if write { 1 } else { 0 }], values)
  let h = @basics.dest_imp(@kernel.concl(fact)).0
  let applied = @bool.mp(fact, @kernel.assume_rule(h))
  let defs = [
    "smem_ind", "f_inst", "inst_mems", "s_mems", "typeof_num", "bits_num", "t_num_length",
    "tp_num_length", "store_packed", "load_packed", "map_option", "load_vec", "t_vec_length",
  ].map(@wasm.thm)
  let cond = @bool.undisch(
    @tactics.prove(
      @bool.mk_imp(h, req),
      seq([
        @tactics.disch_tac,
        rw(defs + [applied, l("EL"), l("HD")]),
        @tactics.conv_tac(@wasm.compute_conv([])),
      ]),
    ),
  )
  let step = @bool.mp(raw, cond)
  @bool.disch(
    h,
    @simp.pure_rewrite_rule(
      ths([
        @wasm.thm("s_mems_update"),
        @wasm.thm("list_update"),
        @wasm.thm("s_mems"),
      ]),
    )(step),
  )
}

///|
fn all_accesses() -> Array[@kernel.Thm] raise {
  let facts = slice_facts()
  [0, 1, 2, 3].map(i => access_proof(facts, i >= 2, i % 2 == 1)) +
  [access_proof(facts,false,false,vector=true)]
}

///|
priv struct Cell {
  bytes : @kernel.Term
  size : Int32
  length : @kernel.Thm
  children : (Cell, Cell)?
}

///|
priv struct MemoryRules {
  accesses : Array[@kernel.Thm]
  empty : Cell
  leaf : @kernel.Thm
  left : @kernel.Thm
  right : @kernel.Thm
  across : @kernel.Thm
  add : @kernel.Thm
  compute : @equal.Conv
  memo : Map[@kernel.Term, @kernel.Thm]
}

///|
fn Cell::chunk(bytes : @kernel.Term) -> Cell raise {
  let size = @basics.dest_list(bytes).length()
  let length = @equal.thenc(
    @simp.pure_rewrite_conv(ths([@lists.thm("LENGTH")])),
    @calc_num.num_reduce_conv,
  )(
    @basics.mk_icomb(
      @basics.mk_mconst(
        "LENGTH",
        @basics.mk_fun_ty(@kernel.type_of(bytes), @kernel.type_of(tm("0"))),
      ),
      bytes,
    ),
  )
  { bytes, size, length, children: None, }
}

///|
fn MemoryRules::new() -> MemoryRules raise {
  let pre = "(pre : \{bs})"
  let mid = "(mid : \{bs})"
  let post = "(post : \{bs})"
  let sibling = "(sibling : \{bs})"
  let parent = "(parent : \{bs})"
  let split = "\{parent} == APPEND(\{pre},APPEND(\{mid},\{post})) → "
  let assoc = @equal.gsym(@lists.thm("APPEND_ASSOC"))
  let proof = (s : String) => {
    @tactics.prove(tm(split + s), seq([@tactics.disch_tac, arw([assoc])]))
  }
  let add = @tactics.prove(
    tm(
      "LENGTH(\{pre}) == (a : Num) && LENGTH(\{post}) == (b : Num) → LENGTH(APPEND(pre,post)) == a+b",
    ),
    seq([strip(), arw([@lists.thm("LENGTH_APPEND")])]),
  )
  {
    accesses: all_accesses(),
    empty: Cell::chunk(tm("(NIL : \{bs})")),
    leaf: @tactics.prove(
      tm("\{mid} == APPEND(NIL,APPEND(mid,NIL))"),
      rw([@lists.thm("APPEND_NIL"), @lists.thm("APPEND")]),
    ),
    across: @tactics.prove(
      tm("\{parent} == APPEND(\{pre},APPEND(\{mid},NIL)) && \{sibling} == APPEND(NIL,APPEND((rest : \{bs}),\{post})) → APPEND(parent,sibling) == APPEND(pre,APPEND(APPEND(mid,rest),post))"),
      seq([strip(),arw([assoc,@lists.thm("APPEND_NIL"),@lists.thm("APPEND")])]),
    ),
    left: proof(
      "APPEND(parent,\{sibling}) == APPEND(pre,APPEND(mid,APPEND(post,sibling)))",
    ),
    right: proof(
      "APPEND(\{sibling},parent) == APPEND(APPEND(sibling,pre),APPEND(mid,post))",
    ),
    add,
    compute: @wasm.compute_conv([]),
    memo: Map([]),
  }
}

///|
fn MemoryRules::join(r : MemoryRules, a : Cell, b : Cell) -> Cell raise {
  let rule = subst_named(r.add, {
    "pre": a.bytes,
    "post": b.bytes,
    "a": @equal.rhs(@kernel.concl(a.length)),
    "b": @equal.rhs(@kernel.concl(b.length)),
  })
  let length = @equal.conv_rule(
    @equal.rand_conv(@calc_num.num_red_conv),
    @bool.mp(rule, @bool.conj(a.length, b.length)),
  )
  {
    bytes: @kernel.rand(@equal.lhs(@kernel.concl(length))),
    size: a.size + b.size,
    length,
    children: Some((a, b)),
  }
}

///|
fn MemoryRules::tree(r : MemoryRules, cells : ArrayView[Cell]) -> Cell raise {
  if cells.length() == 1 {
    return cells[0]
  }
  let k = cells.length() / 2
  r.join(r.tree(cells[:k]), r.tree(cells[k:]))
}

///|
fn MemoryRules::replace(
  r : MemoryRules,
  t : Cell,
  offset : Int32,
  v : Cell,
) -> Cell raise {
  match t.children {
    None => {
      assert_eq(offset, 0)
      assert_eq(t.size, v.size)
      v
    }
    Some((a, b)) =>
      if offset < a.size {
        r.join(r.replace(a, offset, v), b)
      } else {
        r.join(a, r.replace(b, offset - a.size, v))
      }
  }
}

///|
fn MemoryRules::focus(
  r : MemoryRules,
  t : Cell,
  offset : Int32,
  count~ : Int32 = 0,
) -> (Cell, Cell, @kernel.Term, @kernel.Thm) raise {
  if offset == 0 && t.size == count {
    return (r.empty, t, r.empty.bytes, subst_named(r.leaf, { "mid": t.bytes }))
  }
  guard t.children is Some((a, b)) else {
    assert_true(count == 0 || count == t.size)
    assert_eq(offset, 0)
    return (r.empty, t, r.empty.bytes, subst_named(r.leaf, { "mid": t.bytes }))
  }
  // A vector read can span both subtrees. Reassociate just the two
  // exposed slices, keeping the rest of the memory opaque.
  if offset < a.size && a.size < offset + count {
    let n = a.size - offset
    let (pre, x, _, l) = r.focus(a,offset,count=n)
    let (_, y, post, h) = r.focus(b,0,count=count-n)
    let rule = subst_named(r.across,{
      "parent": a.bytes, "sibling": b.bytes, "pre": pre.bytes,
      "mid": x.bytes, "rest": y.bytes, "post": post,
    })
    return (pre,r.join(x,y),post,@bool.mp(rule,@bool.conj(l,h)))
  }
  let left = offset < a.size
  let (target, sibling, at) = if left {
    (a, b, offset)
  } else {
    (b, a, offset - a.size)
  }
  let (pre, mid, post, eq) = r.focus(target, at, count~)
  let rule = subst_named(if left { r.left } else { r.right }, {
    "pre": pre.bytes,
    "mid": mid.bytes,
    "post": post,
    "parent": target.bytes,
    "sibling": sibling.bytes,
  })
  let eq = @bool.mp(rule, eq)
  (
    if left {
      pre
    } else {
      r.join(sibling, pre)
    },
    mid,
    @kernel.rand(@kernel.rand(@equal.rhs(@kernel.concl(eq)))),
    eq,
  )
}

///|
fn MemoryRules::eval(r : MemoryRules, t : @kernel.Term) -> @kernel.Thm raise {
  if r.memo.get(t) is Some(th) {
    return th
  }
  let th = (r.compute)(t)
  r.memo[t] = th
  th
}

///|
fn arg_rewrite(n : Int32, conv : @equal.Conv) -> @equal.Conv {
  let mut c = @equal.rand_conv(conv)
  for _ in 0..<n {
    c = @equal.rator_conv(c)
  }
  c
}

///|
fn MemoryRules::access(
  r : MemoryRules,
  root : Ref[Cell],
  s : @kernel.Term,
  f : @kernel.Term,
  b : @kernel.Term,
  vals : Array[@kernel.Term],
) -> @kernel.Thm raise {
  let op = @logic.head_name(b)
  if op == "Memory_copy" || op == "Memory_fill" {
    return r.bulk(root.val, s, f, op, vals)
  }
  let args = @basics.strip_comb(b).1.to_array()
  let write = op == "Store"
  let vector = op == "Load_vec"
  let packed = @logic.head_name(args[1]) == "SOME"
  let k = @kernel.rand(
    @kernel.rand(vals[vals.length() - (if write { 2 } else { 1 })]),
  )
  let v = @kernel.rand(@kernel.rand(vals.last().unwrap()))
  let rule = r.accesses[if vector { 4 } else { (if write { 2 } else { 0 }) + (if packed { 1 } else { 0 }) }]
  let args = {
    "k": k,
    "v": v,
    "a": args[if vector { 1 } else { 2 }],
    "off": args[if vector { 2 } else { 3 }],
    "fs": @basics.strip_comb(s).1.to_array()[0],
    "ls": @basics.strip_comb(f).1.to_array()[0],
  }
  let ant = @basics.conjuncts(
    @basics.dest_imp(@kernel.concl(subst_named(rule, args))).0,
  ).to_array()
  let address = r.eval(@equal.lhs(ant[0]))
  let offset = @nums.dest_small_numeral(@equal.rhs(@kernel.concl(address))).to_int()
  let (pre, mid, post, eq) = r.focus(root.val, offset, count=if vector { 16 } else { 0 })
  args["pre"] = pre.bytes
  args["post"] = post
  args["mid"] = mid.bytes
  let size = @equal.sym(mid.length)
  let (after, req) = if write {
    let change = r.eval(@equal.lhs(ant[2]))
    let out = Cell::chunk(@equal.rhs(@kernel.concl(change)))
    args["out"] = out.bytes
    root.val = r.replace(root.val, offset, out)
    (
      r.focus(root.val, offset).3,
      @bool.conj(size, @bool.conj(change, @kernel.trans(out.length, size))),
    )
  } else {
    (eq, size)
  }
  let step = @bool.mp(
    subst_named(rule, args),
    @bool.conj(@kernel.trans(address, @equal.sym(pre.length)), req),
  )
  let restore = (eq : @kernel.Thm) => {
    arg_rewrite(3, arg_rewrite(1, @equal.rand_conv(_ => @equal.sym(eq))))
  }
  let step = @equal.conv_rule(arg_rewrite(5, restore(eq)), step)
  let step = @equal.conv_rule(arg_rewrite(2, restore(after)), step)
  if write {
    step
  } else {
    @equal.conv_rule(@equal.rand_conv(t => r.eval(t)), step)
  }
}

///|
let canary_word = "(word(2863311530) : Word[32])"

///|
fn scratch_image(r : MemoryRules) -> (Cell, @kernel.Thm) raise {
  let l = @lists.thm
  let x = canary_word
  let split = @tactics.prove(
    tm(
      "∀ m : Num, ∀ n : Num, REPLICATE(m+n,\{x}) == APPEND(REPLICATE(m,\{x}),REPLICATE(n,\{x}))",
    ),
    seq([
      @nums.induct_tac,
      arw([l("REPLICATE"), l("APPEND"), @arith.thm("ADD_CLAUSES")]),
    ]),
  )
  let pair = @tactics.prove(
    tm(
      "∀ m : Num, ∀ n : Num, words_bytes(REPLICATE(m+n,\{x})) == APPEND(words_bytes(REPLICATE(m,\{x})),words_bytes(REPLICATE(n,\{x})))",
    ),
    rw([split, thm("words_bytes_append")]),
  )
  let one = @wasm.compute_conv([thm("words_bytes")])(
    tm("words_bytes(REPLICATE(1,\{x}))"),
  )
  let cache : Map[Int32, (Cell, @kernel.Thm)] = {
    1: (Cell::chunk(@equal.rhs(@kernel.concl(one))), one),
  }
  fn build(n : Int32) -> (Cell, @kernel.Thm) raise {
    if cache.get(n) is Some(pair) {
      return pair
    }
    let k = n / 2
    let (a, ta) = build(k)
    let (b, tb) = build(n - k)
    let eq = @equal.conv_rule(
      @calc_num.num_reduce_conv,
      specialize(pair, ["\{k}", "\{n-k}"]),
    )
    let app = @kernel.rator(@kernel.rator(@equal.rhs(@kernel.concl(eq))))
    let result = (
      r.join(a, b),
      @kernel.trans(eq, @kernel.mk_comb_rule(@equal.ap_term(app, ta), tb)),
    )
    cache[n] = result
    result
  }
  build(1022)
}

///|
fn image_conv(prefix : @kernel.Thm, suffix : @kernel.Thm) -> @equal.Conv {
  let data = @equal.thenc(
    arg_rewrite(1, _ => prefix),
    @equal.rand_conv(_ => @equal.sym(suffix)),
  )
  arg_rewrite(
    1,
    arg_rewrite(1, arg_rewrite(3, arg_rewrite(1, @equal.rand_conv(data)))),
  )
}

///|
/// Only the initial bounds check needs the size of the tree. The ordinary
/// packed operations produced by each unfolding use access above.
fn MemoryRules::bulk(
  r : MemoryRules,
  root : Cell,
  s : @kernel.Term,
  f : @kernel.Term,
  op : String,
  vals : Array[@kernel.Term],
) -> @kernel.Thm raise {
  let words = vals[vals.length()-3:].to_owned().map(v => @kernel.rand(@kernel.rand(v)))
  let num = (w : @kernel.Term) => @nums.dest_small_numeral(@kernel.rand(w))
  let n = num(words[2])
  let direction = if n == 0L {
    "zero"
  } else if op == "Memory_fill" || num(words[0]) <= num(words[1]) {
    "up"
  } else {
    "down"
  }
  let args = words + (if n == 0L { [] } else { [tm("\{n - 1L}")] })
  let store = "Wstore((fs : List[Cl]),NIL,[(Limit_t(0,NONE),(data : \{bs}))],NIL,NIL,NIL)"
  let frame = "Wframe((ls : List[Value]),\{witness_inst})"
  let rule = @bool.ispecl(
    @list.List(args + [tm("(NIL : List[Value])"), tm(store), tm(frame), tm("0")]),
    thm(op.to_lower() + "_" + direction + "_step"),
  )
  let need = @basics.dest_imp(@kernel.concl(rule)).0
  let len = tm("LENGTH((data : \{bs})) == \{root.size}")
  let side = @tactics.prove(
    @bool.mk_imp(len, need),
    seq([
      @tactics.disch_tac,
      arw([
        @wasm.thm("s_mems"), @wasm.thm("mem_length"), @lists.thm("EL"),
        @lists.thm("HD"), @pair.thm("SND"),
      ]),
      @tactics.conv_tac(r.compute),
    ]),
  )
  let step = @bool.conjunct1(@bool.mp(rule, @bool.undisch(side)))
  let step = @equal.conv_rule(
    @equal.thenc(arg_rewrite(3, r.compute), @equal.rand_conv(r.compute)),
    step,
  )
  let concrete = subst_named(@bool.disch(len, step), {
    "data": root.bytes,
    "fs": @basics.strip_comb(s).1.to_array()[0],
    "ls": @basics.strip_comb(f).1.to_array()[0],
  })
  @bool.mp(concrete, root.length)
}

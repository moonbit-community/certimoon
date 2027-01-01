// The compiler renumbers locals in the release. A single existential
// list supplies all dead values, so no assumption on a stale symbol or
// counter crosses a join. Only the referenced entries need witnesses.

///|
pub let source = "(input : List[Word[8]])"

///|
pub let history = "(hist : List[Word[8]])"

///|
pub let capacity = "LENGTH((buf : List[Word[8]]))"

///|
let bit_end = "8*LENGTH(\{source})"

///|
let remaining = "8*LENGTH(input)-p"

///|
let command_vars : String = raw_vars + "∀ outer : Num, ∀ s_rank : Num, "

///|
let head_scan = "zscan(SUC(fuel),seed,win,input,LENGTH(buf),ZState(p,hist,Header))"

///|
let tokens_scan = "zscan(SUC(fuel),seed,win,input,LENGTH(buf),ZState(p,hist,\{token_phase}))"

///|
let next_block = "zafter(seed,win,input,LENGTH(buf),fuel,p,hist,last)"

///|
fn registers(
  extra : Array[String],
  facts : String,
  live : Array[(Int32, String)],
  cursor~ : Bool = false,
) -> String {
  let fields = ["i", "p", "b", "fuel", "last"] + extra
  let framed = active_leaf.val.unwrap().framed
  let mutable = raw_params() + Array::make(if framed { 21 } else { 22 }, "")
  // The framed specialization mutates its origin argument as the cursor.
  let mapping = [0,1,2,3,6,7,8,9,11,10,12,13,14,16,15,17,18,20,21,23,19,24,22,25,26,27,0,28,29]
  let src_mapping = [2,3,5,6,9,10,13,12,1,16,25,17,26,27,11,20,19,28,29,22,21,30,18,15,23,31,2,14,24]
  for
    (k, v) in [
      (8, "i"),
      (6, "b"),
      (7, "le_bits(input,p,b)"),
      (14, "LENGTH(hist)"),
      (27, "last"),
    ] +
    live {
    // The proof's register numbers are stable across compiler builds.
    // Map them to the optimized member function's actual local indices.
    let slot = if source_leaf() { src_mapping[k] } else if !framed { mapping[k] } else if k == 8 { 1 } else if mapping[k] < 11 { mapping[k]+2 } else { mapping[k]+1 }
    mutable[slot] = "word(\{v})"
  }
  let mut bind = "∃ ws : \{ws_ty}, ∃ hist : \{bs}, " +
    fields
    .map(x => {
      let ty = if ["ll", "dl", "tree", "lens", "xs"].contains(x) {
        ns
      } else {
        "Num"
      }
      "∃ \{x} : \{ty}, "
    })
    .join("")
  let locals = hol_list(
    mutable.mapi((k, v) => if v == "" { "EL(\{k},dead)" } else { i32(v) }),
  )
  bind += "∃ dead : List[Value], "
  let facts = "LENGTH(ws) == 1022 && val((work : Word[32]))+4096 <= 4294967296 && (zfact : Bool) && \{limits} && !(val((nw : Word[32])) < 4096) && \{seed_limits} && \{window_limit()} && i <= LENGTH(input) && LENGTH(hist) <= LENGTH(buf) && p+b == 8*i && b <= 31 && last < 2 && \{facts}"
  state_lambda +
  "vs == NIL && (\{bind}\{facts} && lc == \{locals} && \{history_mem(cursor~)}(h))"
}

///|
/// Only bind the witnesses that survive the symbolic executor's equality
/// elimination. Unchanged witnesses have the name of the incoming field.
pub fn witnesses(changes : Map[String, String]) -> @tactics.Tactic {
  @tactics.repeat_tac(g => {
    let (v, body) = @basics.dest_exists(g.1)
    guard v is Var(name, _) else { return @tactics.no_tac(g) }
    let name = name.replace_all(old="'", new="")
    if name == "dead" {
      let empty = tm(i32("word(0)"))
      let spare = Array::make(32, empty)
      let mut assigned = false
      for c in @basics.conjuncts(body) {
        guard @logic.args_of(c, "=", 2) is Some([x, y]) else { continue }
        for (a, b) in [(x, y), (y, x)] {
          if @logic.args_of(a, "EL", 2) is Some([k, xs]) && xs == v {
            spare[@nums.dest_small_numeral(k).to_int()] = b
            assigned = true
          }
        }
      }
      if assigned {
        let ls = @lists.mk_list(@list.List(spare), @kernel.type_of(empty))
        return seq([
          @tactics.exists_tac(ls),
          @tactics.conv_tac(@logic.norm_conv(extra=[@lists.thm("EL_CONS")])),
        ])(g)
      }
    }
    let x = match changes.get(name) {
      Some(s) => tm(s)
      None => @kernel.mk_var(name, @kernel.type_of(v))
    }
    @tactics.exists_tac(x)(g)
  })
}

///|
pub fn get_fact(
  name : String,
  args : Array[String],
  tac~ : @tactics.Tactic = @int.asm_arith_tac,
) -> @tactics.Tactic raise {
  seq([
    @tactics.mp_tac(at(name, args)),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([tac, @tactics.disch_then(t => @tactics.strip_assume_tac(t))]),
    ),
  ])
}

///|
fn comparisons() -> @tactics.Tactic raise {
  seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([
          thm("val_ult"),
          thm("val_ule"),
          thm("val_ugt"),
          thm("val_uge"),
          arith("∀ x : Num, ∀ y : Num, (x > y) == (y < x)"),
          arith("∀ x : Num, ∀ y : Num, (x >= y) == (y <= x)"),
          @equal.gsym(@words.thm("VAL_EQ_0")),
          @equal.gsym(@words.thm("VAL_EQ")),
        ]),
      ),
    ),
    val_words_tac(),
  ])
}

///|
fn ranked_by(measure : String) -> @tactics.Tactic raise {
  seq([
    strip(),
    arw([]),
    exs([measure]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([witnesses({}), arw([]), @int.asm_arith_tac]),
      ]),
    ),
  ])
}

///|
fn token_registers(
  extra : Array[String],
  facts : String,
  live : Array[(Int32, String)],
) -> String {
  registers(
    ["mode", "ll", "dl"] + extra,
    "!(mode == 0) && mode < 3 && zbooks(ws,mode,ll,dl) && \{facts}",
    [(23, "mode")] + live,
  )
}

///|
fn blocks(rank : String) -> String {
  registers(
    ["mode", "ll", "dl"],
    "zbooks(ws,mode,ll,dl) && (mode == 0 → b < 8) && mode < 3 && \{remaining} <= fuel && zscan(SUC(fuel),seed,win,input,LENGTH(buf),ZState(p,hist,if mode == 0 { Header } else { \{token_phase} })) == \{res} && \{rank}",
    [(23, "mode")],
  )
}

///|
fn tokens() -> String {
  token_registers(
    [],
    "\{remaining} <= outer && \{remaining} <= fuel && \{tokens_scan} == \{res}",
    [],
  )
}

///|
fn end_block() -> String {
  registers(
    [],
    "b < 8 && \{remaining} < outer && \{remaining} < fuel && \{next_block} == \{res}",
    [(23, "0")],
  )
}

///|
fn trailer_start() -> String {
  registers([], "b < 8 && zend(i,hist) == \{res}", [],cursor=true)
}

///|
fn initial_blocks() -> String {
  blocks("\{remaining} < 8*LENGTH(input)+1")
}

///|
fn back_edge() -> String {
  blocks("\{remaining} < outer")
}

///|
fn outer_labels() -> Array[String] {
  if source_leaf() {
    [back_edge(), member_q()]
  } else {
    [back_edge(), member_q(), member_q()]
  }
}

///|
priv struct RawLeaf {
  code : @kernel.Term
  framed : Bool
  ranged : Bool
  source : Bool
}

///|
fn source_leaf() -> Bool {
  active_leaf.val is Some({ source: true, .. })
}

///|
/// Scope the compiler's specialization to the duration of this replay.
let active_leaf : Ref[RawLeaf?] = Ref::{ val: None }

///|
fn member_code() -> @kernel.Term {
  active_leaf.val.unwrap().code
}

///|
fn member_inner() -> @kernel.Term raise {
  if source_leaf() {
    return member_code()
  }
  let block = @basics.dest_list(member_code()).to_array().last().unwrap()
  guard @logic.head_name(block) == "Block" else { raise Failure("expected raw block") }
  @kernel.rand(block)
}

///|
fn member_ops() -> @kernel.Term raise {
  let (_, outer, _) = split_loop(member_inner())
  outer
}

///|
fn cut(
  name : String,
  pre : String,
  ops : Array[@kernel.Term],
  post : String,
  labels : Array[String],
  vcs : Array[@tactics.Tactic],
  inner~ : Bool = false,
  rules~ : Array[String] = [],
) -> Fragment raise {
  let active_rules = if source_leaf() {
    rules.map(r => match r {
      "zws_load" => "source_ws_load"
      "zws_const_1" => "source_ws_const_1"
      "zws_const_256" => "source_ws_const_256"
      "zws_store" => "source_ws_store"
      _ => r
    })
  } else {
    rules
  }
  fragment(
    name,
    command_vars + (if inner { "∀ r : Num, " } else { "" }),
    member_q(),
    pre,
    ops,
    post,
    hol_list(labels),
    vcs,
    rules=active_rules + @logic.step_rules,
    rws=[@lists.thm("EL_CONS")],
  )
}

///|
pub fn use_words() -> @tactics.Tactic {
  @logic.use_eqs(t => {
    guard @logic.args_of(t, "=", 2) is Some([lhs, _]) else { return false }
    ["word_and", "word_add", "word_sub", "word_jushr", "word_jshl", "zpick"].contains(
      @logic.head_name(lhs),
    )
  })
}

///|
fn loop_parts(
  ops : Array[@kernel.Term],
) -> (Array[@kernel.Term], @kernel.Term, Array[@kernel.Term]) raise {
  split_loop(@lists.mk_list(@list.List(ops), @kernel.type_of(ops[0])))
}

///|
fn if_ops(op : @kernel.Term) -> @kernel.Term raise {
  guard @logic.args_of(op, "If", 3) is Some([_, yes, _]) else {
    raise Failure("expected if")
  }
  yes
}

///|
/// The two selection blocks surround the compact fixed search and the
/// table search. Length, distance and history are shared after each join.
fn token_path(k : Int32) -> Array[@kernel.Term] raise {
  let body = @kernel.rand(@basics.dest_list(member_ops()).head().unwrap())
  let ops = @basics.dest_list(body).to_array()[1:].to_owned()
  if k == 0 {
    return ops
  }
  let tail = loop_parts(ops).2
  if k == 2 {
    return tail
  }
  loop_parts(tail).2
}

///|
fn search_block(lit : Bool) -> Array[@kernel.Term] raise {
  let ops = token_path(if lit { 0 } else { 2 })
  @basics.dest_list(@kernel.rand(ops[if lit { 0 } else { 18 }])).to_array()
}

///|
fn token_parts(
  k : Int32,
) -> (Array[@kernel.Term], @kernel.Term, Array[@kernel.Term]) raise {
  if k == 0 || k == 2 {
    if source_leaf() {
      let inner = @basics.dest_list(@kernel.rand(search_block(k == 0)[0])).to_array()
      return loop_parts(loop_parts(inner[4:].to_owned()).2)
    }
    return loop_parts(split_loop(if_ops(search_block(k == 0)[3])).2)
  }
  let ops = token_path(k - 1)
  loop_parts(ops[if k == 1 { 1 } else if k == 3 { 19 } else { 0 }:].to_owned())
}

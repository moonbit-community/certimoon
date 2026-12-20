// Cut points use the release local numbers. Dead locals are existential
// words, so no assumption on a stale symbol or counter crosses a join.

///|
let source = "(input : List[Word[8]])"

///|
let history = "(hist : List[Word[8]])"

///|
let capacity = "LENGTH((buf : List[Word[8]]))"

///|
let bit_end = "8*LENGTH(\{source})"

///|
let remaining = "8*LENGTH(input)-p"

///|
let command_vars : String = zvars + "∀ outer : Num, "

///|
let head_scan = "zscan(SUC(fuel),input,LENGTH(buf),ZState(p,hist,Header))"

///|
let tokens_scan = "zscan(SUC(fuel),input,LENGTH(buf),ZState(p,hist,\{token_phase}))"

///|
let next_block = "zafter(input,LENGTH(buf),fuel,p,hist,last)"

///|
fn registers(
  extra : Array[String],
  facts : String,
  live : Array[(Int32, String)],
) -> String {
  let fields = ["i", "p", "b", "fuel", "last"] + extra
  let mutable = Array::make(13, "")
  for
    (k, v) in [
      (6, "i"),
      (8, "b"),
      (9, "le_bits(input,p,b)"),
      (10, "LENGTH(hist)"),
      (17, "zwindow(input)"),
      (18, "last"),
    ] +
    live {
    mutable[k - 6] = "word(\{v})"
  }
  let mut bind = "∃ hist : \{bs}, " +
    fields.map(x => "∃ \{x} : Num, ").join("")
  for k, v in mutable {
    if v == "" {
      mutable[k] = "dead\{k}"
      bind += "∃ dead\{k} : Word[32], "
    }
  }
  let facts = "\{limits} && !(val((nw : Word[32])) < 16) && zwindow(input) <= 32768 && i <= LENGTH(input) && LENGTH(hist) <= LENGTH(buf) && p+b == 8*i && b <= 20 && last < 2 && \{facts}"
  state_lambda +
  "vs == NIL && (\{bind}\{facts} && lc == \{values(reg_vars+mutable)} && \{history_mem()}(h))"
}

///|
/// Only bind the witnesses that survive the symbolic executor's equality
/// elimination. Unchanged witnesses have the name of the incoming field.
fn witnesses(changes : Map[String, String]) -> @tactics.Tactic {
  @tactics.repeat_tac(g => {
    let (v, _) = @basics.dest_exists(g.1)
    guard v is Var(name, _) else { return @tactics.no_tac(g) }
    let name = name.replace_all(old="'", new="")
    let x = match changes.get(name) {
      Some(s) => tm(s)
      None => @kernel.mk_var(name, @kernel.type_of(v))
    }
    @tactics.exists_tac(x)(g)
  })
}

///|
fn get_fact(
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
    @tactics.conj_tac,
    @tactics.first(
      @list.List([
        solve(@int.asm_arith_tac),
        seq([witnesses({}), arw([]), @int.asm_arith_tac]),
      ]),
    ),
  ])
}

///|
fn blocks(rank : String) -> String {
  registers(
    ["mode"],
    "b < 8 && mode < 2 && \{remaining} <= fuel && zscan(SUC(fuel),input,LENGTH(buf),ZState(p,hist,if mode == 0 { Header } else { \{token_phase} })) == \{res} && \{rank}",
    [(16, "mode")],
  )
}

///|
fn tokens() -> String {
  registers(
    [],
    "b < 8 && \{remaining} <= outer && \{remaining} <= fuel && \{tokens_scan} == \{res}",
    [(16, "1")],
  )
}

///|
fn end_block() -> String {
  registers(
    [],
    "b < 8 && \{remaining} < outer && \{remaining} < fuel && \{next_block} == \{res}",
    [(16, "0")],
  )
}

///|
fn trailer_start() -> String {
  registers([], "b < 8 && ztrailer(input,i,hist) == \{res}", [])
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
  [back_edge(), member_q(), member_q()]
}

///|
fn member_ops() -> @kernel.Term raise {
  let code = @wasm.code_of_wat(zlib_func_2_wat)
  let (_, outer, _) = split_loop(
    @kernel.rand(@basics.dest_list(code).head().unwrap()),
  )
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
  fragment(
    name,
    command_vars + (if inner { "∀ r : Num, " } else { "" }),
    member_q(),
    pre,
    ops,
    post,
    hol_list(labels),
    vcs,
    rules=rules + @logic.step_rules,
  )
}

///|
fn use_words() -> @tactics.Tactic {
  @logic.use_eqs(t => {
    guard @logic.args_of(t, "=", 2) is Some([lhs, _]) else { return false }
    ["word_and", "word_add", "word_sub", "word_jushr", "word_jshl", "zpick"].contains(
      @logic.head_name(lhs),
    )
  })
}

///|
/// The five loops in the token path decode the literal code, refill the
/// length field, decode the distance, refill its field and copy the match.
fn token_parts(
  k : Int32,
) -> (Array[@kernel.Term], @kernel.Term, Array[@kernel.Term]) raise {
  let body = @kernel.rand(@basics.dest_list(member_ops()).head().unwrap())
  let mut ops = @basics.dest_list(body).to_array()[1:].to_owned()
  for j in 0..<=k {
    let parts = split_loop(
      @lists.mk_list(@list.List(ops), @kernel.type_of(ops[0])),
    )
    if j == k {
      return parts
    }
    ops = parts.2
  }
  raise Failure("missing token loop")
}

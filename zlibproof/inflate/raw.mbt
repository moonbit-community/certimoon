///|
fn initial_locals() -> String {
  let locals = Array::make(if active_leaf.val.unwrap().framed { 21 } else { 22 },zero)
  let params = if source_leaf() {
    source_params(true)
  } else if ranged_leaf() {
    range_params(true)
  } else {
    raw_params()
  }
  values(params + locals)
}

///|
fn member_pre() -> String {
  let setup = raw_setup(active_leaf.val.unwrap().framed)
  state_lambda +
  "vs == NIL && lc == \{initial_locals()} && ((zfact : Bool) && \{limits} && \{setup}) && \{memory(original,seed_frame)}(h)"
}

///|
fn member_header() -> Fragment raise {
  let (ops, _, _) = split_loop(member_inner())
  let q = member_q()
  let off = if active_leaf.val.unwrap().framed { "(origin : Num)" } else { "0" }
  let fail = seq([
    comparisons(),
    take_star(),
    arw(["zraw","zraw_fits","zraw_meta","zkind","zpos","zout","zrest","zdata","zmember_ret"].map(thm) +
      [@lists.thm("REVERSE"), @lists.thm("LENGTH"), @lists.thm("APPEND"), @arith.thm("LE_0")]),
    calc(),
    arw([]),
  ])
  let start = seq([
    comparisons(),
    take_star(),
    arw([thm("zmeta"),thm("star_assoc"),thm("zroom_open")]),
    strip(),
    witnesses({
      "i": off, "p": "8*\{off}", "b": "0", "hist": "(NIL : \{bs})",
      "fuel": "8*LENGTH(\{source})-8*\{off}",
      "last": "0","mode": "0","ll": "(NIL : \{ns})","dl": "(NIL : \{ns})",
    }),
    take_star(),
    arw(["zraw","initial_state","zbooks","le_bits","zmeta","zbuffer_nil","star_assoc"].map(thm)+[@lists.thm("LENGTH")]),
    calc(), strip(), arw([]), @int.asm_arith_tac,
  ])
  let bind = if ranged_leaf() || source_leaf() { "∀ base : Word[32], ∀ shift : Word[32], " } else { "" }
  let ls = if source_leaf() { "[\{q}]" } else { "[\{q},\{q}]" }
  fragment("zraw_header",bind+raw_vars,q,member_pre(),ops,initial_blocks(),ls,
    [fail,start],rws=[@lists.thm("EL_CONS")])
}

///|
fn member_trailer() -> Fragment raise {
  let (_, _, ops) = split_loop(member_inner())
  let q = member_q()
  let finish = seq([
    get_fact("zalign", ["(p : Num)", "(b : Num)", "(i : Num)"]),
    @tactics.pop_assum(t => both([t])),
    resolve_by("zend",[thm("zend")]),
    take_star(),
    arw(["zraw_meta","zmember_ret","zout","zpos","zkind","zraw_fits","zdata","zbuffer"].map(thm)+
        [@lists.thm("LENGTH_REVERSE")]+star_rules()),
    calc(), arw([]),
  ])
  let ls = if source_leaf() { "[\{q}]" } else { "[\{q},\{q}]" }
  fragment("zraw_cursor",raw_vars,q,trailer_start(),ops,q,ls,[finish])
}

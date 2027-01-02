///|
fn initial_locals() -> String {
  let locals = Array::make(21, zero)
  values(source_params(true) + locals)
}

///|
fn member_pre() -> String {
  let setup = raw_setup()
  state_lambda +
  "vs == NIL && lc == \{initial_locals()} && ((zfact : Bool) && \{limits} && \{setup}) && \{memory(original,seed_frame)}(h)"
}

///|
fn member_header() -> Fragment raise {
  let (ops, _, _) = split_loop(member_code())
  let q = member_q()
  let off = "(origin : Num)"
  let fail = seq([
    comparisons(),
    take_star(),
    arw(
      [
        "zraw", "zraw_fits", "zraw_meta", "zkind", "zpos", "zout", "zrest", "zdata",
        "zmember_ret",
      ].map(thm) +
      [
        @lists.thm("REVERSE"),
        @lists.thm("LENGTH"),
        @lists.thm("APPEND"),
        @arith.thm("LE_0"),
      ],
    ),
    calc(),
    arw([]),
  ])
  let start = seq([
    comparisons(),
    take_star(),
    arw([thm("zmeta"), thm("star_assoc"), thm("zroom_open")]),
    strip(),
    witnesses({
      "i": off,
      "p": "8*\{off}",
      "b": "0",
      "hist": "(NIL : \{bs})",
      "fuel": "8*LENGTH(\{source})-8*\{off}",
      "last": "0",
      "mode": "0",
      "ll": "(NIL : \{ns})",
      "dl": "(NIL : \{ns})",
    }),
    take_star(),
    arw(
      [
        "zraw", "initial_state", "zbooks", "le_bits", "zmeta", "zbuffer_nil", "star_assoc",
      ].map(thm) +
      [@lists.thm("LENGTH")],
    ),
    calc(),
    strip(),
    arw([]),
    @int.asm_arith_tac,
  ])
  let bind = "∀ base : Word[32], ∀ shift : Word[32], "
  fragment(
    "zraw_header",
    bind + raw_vars,
    q,
    member_pre(),
    ops,
    initial_blocks(),
    "[\{q}]",
    [fail, start],
    rws=[@lists.thm("EL_CONS")],
  )
}

///|
fn member_trailer() -> Fragment raise {
  let (_, _, ops) = split_loop(member_code())
  let q = member_q()
  let finish = seq([
    get_fact("zalign", ["(p : Num)", "(b : Num)", "(i : Num)"]),
    @tactics.pop_assum(t => both([t])),
    resolve_by("zend", [thm("zend")]),
    take_star(),
    arw(
      [
        "zraw_meta", "zmember_ret", "zout", "zpos", "zkind", "zraw_fits", "zdata",
        "zbuffer",
      ].map(thm) +
      [@lists.thm("LENGTH_REVERSE")] +
      star_rules(),
    ),
    calc(),
    arw([]),
  ])
  fragment("zraw_cursor", raw_vars, q, trailer_start(), ops, q, "[\{q}]", [
    finish,
  ])
}

// A new call cannot assume that any tape or hash entry is initialized.
// Consume the private scratch prefix and retain the caller's suffix.

///|
let tick_ws : String = "(private0 : " + bs + ")"

///|
let tick_gap : String = "(gap : " + bs + ")"

///|
let tick_extra : String = "(extra : " + bs + ")"

///|
fn tick_run(
  th : @kernel.Thm,
  tac : @tactics.Tactic,
  k : @tactics.ThmTactic,
) -> @tactics.Tactic {
  seq([
    @tactics.mp_tac(th),
    @tactics.thenl(@tactics.ants_tac, @list.List([tac, @tactics.disch_then(k)])),
  ])
}

///|
fn tick_cut() -> Unit raise {
  let x = "(data : " + bs + ")"
  let n = "(n : Num)"
  for
    (name, ty, size) in [
      ("bytes", bs, n),
      ("words", active_words, "4*" + n),
      ("cell", "Word[32]", "4"),
    ] {
    let popped = "(popped : " + ty + ")"
    let len = if name == "cell" { "true" } else { "LENGTH(popped) == n" }
    let raw = if name == "cell" {
      "serialise_i32(popped)"
    } else if name == "words" {
      "words_bytes(popped)"
    } else {
      "popped"
    }
    let prefix = "take(" + size + "," + x + ")"
    let tail = "drop(" + size + "," + x + ")"
    let _ = lemma(
      "se_pop_" + name,
      "∀ data : " +
      bs +
      ", " +
      (if name == "cell" { "" } else { "∀ n : Num, " }) +
      size +
      " <= LENGTH(data) → (∃ popped : " +
      ty +
      ", ∃ left : " +
      bs +
      ", " +
      len +
      " && data == APPEND(" +
      raw +
      ",left) && LENGTH(left)+" +
      size +
      " == LENGTH(data))",
      seq([
        gen,
        @tactics.disch_tac,
        have(
          "LENGTH(" + prefix + ") == " + size,
          seq([@tactics.match_mp_tac(thm("length_take")), arw([])]),
        ),
        if name == "words" {
          tick_run(
            at("crc_pack_dirty", [n, prefix]),
            arw([]),
            se_open([popped], a => {
              seq([
                @tactics.strip_assume_tac(a),
                se_witness([popped, tail]),
                arw([thm("bulk_join"), thm("length_drop")]),
                @int.asm_arith_tac,
              ])
            }),
          )
        } else {
          seq([
            se_witness([
              if name == "cell" {
                "deserialise_i32(" + prefix + ")"
              } else {
                prefix
              },
              tail,
            ]),
            @simp.asm_simp_tac(
              ths([thm("crc_pack_four"), thm("bulk_join"), thm("length_drop")]),
            ),
            @int.asm_arith_tac,
          ])
        },
      ]),
    )
  }
}

///|
fn Emission::work_vars(e : Emission) -> Array[String] {
  [word("m4"), word("m5"), tick_gap] +
  e.scratch(false).map(x => x.1) +
  [tick_extra]
}

///|
fn Emission::work_bytes(e : Emission, done : Bool) -> String {
  let cells = if done {
    if e.mode == 1 {
      [
        "word(LENGTH(" + active_ts + "))",
        "wasm_bool(fast_use_fixed((rembits : Num)," +
        raw_size +
        "," +
        e.rate() +
        "))",
      ]
    } else {
      [word("tcount"), word("btag")]
    }
  } else {
    [word("m4"), word("m5")]
  }
  se_join_bytes(
    cells.map(x => "serialise_i32(" + x + ")") +
    [tick_gap] +
    e.scratch(done).map(x => "words_bytes(" + x.1 + ")") +
    [tick_extra],
  )
}

///|
fn tick_work(e : Emission) -> Unit raise {
  let ws = e.work_vars()
  let lim = if e.mode == 1 { "196656" } else { "360496" }
  let sizes = ["LENGTH(gap) == 40"] +
    e.scratch(false).map(x => "LENGTH(" + x.1 + ") == " + x.2.to_string())
  let bind = ws
    .map(x => "∃ " + x[1:x.length() - 1].to_owned() + ", ")
    .join("")
  let mut proof = seq([se_witness(ws), arw([]), @int.asm_arith_tac])
  let extra = e.scratch(false)
  let args = [("cell", ""), ("cell", ""), ("bytes", "40")] +
    extra.map(x => ("words", x.2.to_string()))
  for i = args.length() - 1; i >= 0; i = i - 1 {
    let (ty, n) = args[i]
    let rem = (k : Int32) => {
      if k == 0 {
        tick_ws
      } else if k == args.length() {
        tick_extra
      } else {
        "(wrest_" + k.to_string() + " : " + bs + ")"
      }
    }
    let next = proof
    let cut = at(
      "se_pop_" + ty,
      [rem(i)] + (if ty == "cell" { [] } else { [n] }),
    )
    proof = tick_run(
      cut,
      @int.asm_arith_tac,
      se_open([ws[i], rem(i + 1)], a => {
        seq([@tactics.strip_assume_tac(a), next])
      }),
    )
  }
  let _ = lemma(
    "se_workspace_" + e.mode.to_string(),
    "∀ private0 : " +
    bs +
    ", " +
    lim +
    " <= LENGTH(private0) → (" +
    bind +
    sizes.join(" && ") +
    " && private0 == " +
    e.work_bytes(false) +
    ")",
    seq([gen, @tactics.disch_tac, proof]),
  )
}

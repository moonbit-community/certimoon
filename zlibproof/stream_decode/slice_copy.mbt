// The dictionary path also executes memory.copy for a supplied empty
// dictionary. Keep the memory size check explicit for this case.

///|
let sd_bulk_d = "word_add(\{word("p")},\{word("j")})"

///|
let sd_bulk_s = "word_add(\{word("src")},\{word("i")})"

///|
let sd_bulk_n = "val(\{word("k")})"

///|
let sd_bulk_ys = "(ys : \{bs})"

///|
let sd_bulk_guard : String = "val(\{word("p")})+LENGTH(\{sd_xs}) <= 4294967296 && val(\{word("j")})+\{sd_bulk_n} <= LENGTH(xs) && " +
  "val(p)+val(j) < 4294967296 && val(\{word("src")})+LENGTH(\{sd_bulk_ys}) <= 4294967296 && " +
  "val(\{word("i")})+\{sd_bulk_n} <= LENGTH(ys) && val(src)+val(i) < 4294967296"

///|
fn sd_bulk_contents(
  xs : String,
  j : String,
  ys : String,
  i : String,
  n : String,
) -> String {
  "APPEND(take(\{j},\{xs}),APPEND(take(\{n},drop(\{i},\{ys})),drop(\{n},drop(\{j},\{xs}))))"
}

///|
fn sd_bulk_assertion(initial : Bool) -> String {
  let data = if initial {
    sd_xs
  } else {
    sd_bulk_contents(
      sd_xs,
      "val(\{word("j")})",
      sd_bulk_ys,
      "val(\{word("i")})",
      sd_bulk_n,
    )
  }
  let mem = region([
    "pts(val(\{word("p")}),\{data})",
    "pts(val(\{word("src")}),\{sd_bulk_ys})",
  ])
  if initial {
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => val(\{sd_bulk_d})+\{sd_bulk_n} <= ms && val(\{sd_bulk_s})+\{sd_bulk_n} <= ms && (\{mem})(gs,ms,h)"
  } else {
    mem
  }
}

///|
fn sd_bulk_contract() -> Contract {
  let params = ["p", "j", "src", "i", "k"]
  exact_contract(
    7,
    params,
    ["xs : " + bs, "ys : " + bs],
    params,
    [],
    sd_bulk_assertion(true),
    sd_bulk_assertion(false),
    req=sd_bulk_guard,
    name="copy_slice",
  )
}

///|
fn sd_bulk_rule() -> Unit raise {
  let d = sd_bulk_d
  let s = sd_bulk_s
  let n = sd_bulk_n
  let j = "val(\{word("j")})"
  let i = "val(\{word("i")})"
  let p = "val(\{word("p")})"
  let src = "val(\{word("src")})"
  let old = "take(\{n},drop(\{j},\{sd_xs}))"
  let data = "take(\{n},drop(\{i},\{sd_bulk_ys}))"
  let frame = region([
    "pts(\{p},take(\{j},\{sd_xs}))",
    "pts(\{p}+\{j}+\{n},drop(\{n},drop(\{j},\{sd_xs})))",
    "pts(\{src},take(\{i},\{sd_bulk_ys}))",
    "pts(\{src}+\{i}+\{n},drop(\{n},drop(\{i},\{sd_bulk_ys})))",
  ])
  let rule = normal(
    at("st_memory_copy", [
      d,
      s,
      word("k"),
      "(v : List[Value])",
      "(l : List[Value])",
      old,
      data,
      frame,
    ]),
  )
  let focus = (base : String, buf : String, off : String) => {
    seq([
      @tactics.mp_tac(at("bulk_focus", [base, buf, off, n])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([arw([]), @tactics.disch_then(u => rw([u]))]),
      ),
    ])
  }
  let _ = lemma(
    "sd_bulk_copy",
    "∀ v : List[Value], ∀ l : List[Value], ∀ p : Word[32], ∀ xs : \{bs}, ∀ fp : \{rty}, " +
    "∀ j : Word[32], ∀ src : Word[32], ∀ ys : \{bs}, ∀ i : Word[32], ∀ k : Word[32], " +
    "\{sd_bulk_guard} → sl_triple(st(APPEND(v,\{values([d,s,"k"])}),l,\{sd_bulk_assertion(true)}),[Memory_copy],st(v,l,\{sd_bulk_assertion(false)}))",
    seq([
      strip,
      @logic.have("\{j} <= LENGTH(\{sd_xs})", @int.asm_arith_tac),
      sd_fact("bulk_slice_length", [sd_xs, j, n], arw([])),
      sd_fact("bulk_slice_length", [sd_bulk_ys, i, n], arw([])),
      @tactics.mp_tac(at("bulk_splice", [p, sd_xs, j, n, data])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([arw([]), @tactics.disch_then(u => rw([u]))]),
      ),
      focus(p, sd_xs, j),
      focus(src, sd_bulk_ys, i),
      @tactics.mp_tac(rule),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @simp.asm_simp_tac(ths([thm("val_add_nowrap")])),
            @int.asm_arith_tac,
          ]),
          seq([
            @logic.beta_goal(),
            @simp.asm_simp_tac(
              ths(
                sd_stars() +
                [
                  thm("val_add_nowrap"),
                  @class.taut(tm("((a && b) && c) == (a && b && c)")),
                ],
              ),
            ),
          ]),
        ]),
      ),
    ]),
  )
}

// Splitting a completed width vector changes only the view of memory.
// The distance builder reads from the original vector at offset nLL.

///|
fn split_rules() -> Unit raise {
  let l = @lists.thm
  let ll = "(ll : \{ns})"
  let dl = "(dl : \{ns})"
  let _ = lemma(
    "zwidth_slices",
    "∀ ws : \{ws_ty}, ∀ ll : \{ns}, ∀ dl : \{ns}, 256 < LENGTH(ll) && zlens(ws,0,APPEND(ll,dl)) && ALL((x : Num) => x <= 15,APPEND(ll,dl)) → zlens(ws,0,ll) && zlens(ws,LENGTH(ll),dl) && ALL((x : Num) => x <= 15,ll) && ALL((x : Num) => x <= 15,dl) && EL(256,ll) == EL(256,APPEND(ll,dl))",
    seq([
      rw([
        thm("zlens"),
        l("ALL_APPEND"),
        l("LENGTH_APPEND"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      strip(),
      arw([l("EL_APPEND")]),
      @tactics.repeat_tac(@tactics.conj_tac),
      strip(),
      @tactics.first(
        @list.List([
          solve(
            seq([
              have(
                "(j : Num) < LENGTH(\{ll})+LENGTH(\{dl})",
                @int.asm_arith_tac,
              ),
              asimp([l("EL_APPEND")]),
            ]),
          ),
          seq([
            have(
              "LENGTH(\{ll})+(j : Num) < LENGTH(ll)+LENGTH(\{dl}) && !(LENGTH(ll)+j < LENGTH(ll))",
              @int.asm_arith_tac,
            ),
            @logic.split_conjs(),
            asimp([
              l("EL_APPEND"),
              arith("∀ a : Num, ∀ b : Num, a+b-a == b"),
            ]),
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn start_build(book : Book, pre : String) -> Fragment raise {
  let (name, index, _, _, _, _) = book.info()
  let init = seq([
    witnesses({ "k": "0" }),
    arw([thm("zzero"), arith("∀ i : Num, !(i < 0)")]),
    calc(),
    rw([]),
  ])
  cut(
    name + "_init",
    pre,
    dyn_parts(index).0,
    book.clean(false),
    dyn_labels(),
    [init],
  )
}

///|
fn split_lengths() -> Fragment raise {
  let lens = partial_lengths
  let n = "(nll : Num)"
  let ll = "widths_take(\{n},\{lens})"
  let dl = "widths_drop(\{n},\{lens})"
  let eob = "EL(256,\{lens})"
  let prep = seq([
    ws_reduce(),
    get_fact(
      "zlens_read",
      [ws, "0", lens, "15", "256"],
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    both([@arith.thm("ADD_CLAUSES")]),
    ws_el(),
    comparisons(),
    have("!((p : Num) == 0)", @int.asm_arith_tac),
    get_fact("zsplit_widths", [n, lens]),
    get_fact(
      "zwidth_slices",
      [ws, ll, dl],
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
  ])
  let bad = seq([
    prep,
    have("\{eob} == 0", @int.asm_arith_tac),
    resolve_by(
      "zexpanded",
      [
        "zexpanded", "dynamic_trees", "ztrees", "dynamic_command", "valid_litlen_tree",
      ].map(thm) +
      commit_rules(),
    ),
    member_done(),
  ])
  let ok = seq([
    prep,
    have("!(\{eob} == 0)", @int.asm_arith_tac),
    witnesses({ "k": "0", "ll": ll, "dl": dl }),
    resolve_by(
      "zexpanded",
      ["zexpanded", "dynamic_trees", "zzero"].map(thm) +
      [
        arith("∀ i : Num, !(i < 0)"),
        arith("∀ a : Num, ∀ b : Num, a+b-a == b"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ],
    ),
    @int.asm_arith_tac,
  ])
  cut(
    "zsplit_lengths",
    expanded(),
    dyn_parts(11).0,
    Book::LitBook.clean(false),
    dyn_labels(),
    [bad, ok],
    rules=["zws_const_256"],
  )
}

///|
fn dynamic_header() -> Fragment raise {
  count_field(0)
  .then_(count_field(1))
  .then_(count_field(2))
  .then_(cl_clear())
  .then_(cl_read_start())
  .then_(cl_read())
  .then_(start_build(CodeBook, cl_done()))
  .then_(Book::CodeBook.build())
  .then_(expand_init())
  .then_(expand_loop())
  .then_(split_lengths())
  .then_(Book::LitBook.build())
  .then_(start_build(DistBook, Book::LitBook.ready()))
  .then_(Book::DistBook.build())
  .then_(Book::LitBook.compile_root())
  .then_(Book::DistBook.compile_root())
}

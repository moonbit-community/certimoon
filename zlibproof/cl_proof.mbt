// The transmitted permutation has no duplicates. Reading its next entry
// updates exactly one element of the inverse permutation in the spec.

///|
fn cl_rules() -> Unit raise {
  let l = @lists.thm
  let xs = "(xs : \{ns})"
  let h = "(h : Num)"
  let i = "(i : Num)"
  let j = "(j : Num)"
  let p = "(p : Num)"
  let common = "∀ input : \{bs}, ∀ p : Num, "
  prim(
    "zdistinct",
    "zdistinct((NIL : \{ns})) == true && zdistinct(CONS(x,xs)) == (!MEM(x,xs) && zdistinct(xs))",
    on="list",
  )
  let _ = lemma(
    "zcl_permutation",
    "zdistinct(cl_order) && ALL((x : Num) => x < 19,cl_order)",
    seq([
      rw([thm("cl_order"), thm("zdistinct"), l("ALL"), l("MEM")]),
      calc(),
      rw([]),
    ]),
  )
  let _ = lemma(
    "zcl_order",
    "∀ i : Num, i < 19 → cl_formula(i) == EL(i,cl_order) && cl_formula(i) < 19",
    seq([
      gen(),
      @tactics.disch_tac,
      @tactics.mp_tac(thm("zcl_permutation")),
      rw([@equal.gsym(l("ALL_EL"))]),
      strip(),
      asimp([thm("cl_formula_correct"), thm("rfc_table_sizes")]),
    ]),
  )
  let _ = lemma(
    "zcl_bound",
    "∀ xs : \{ns}, " +
    common +
    "∀ n : Num, ∀ j : Num, cl_width(xs,input,p,n,j) <= 7",
    seq([
      @lists.list_induct_tac,
      gen(),
      rw([thm("cl_width")]),
      @tactics.try_tac(solve(@int.arith_tac)),
      @tactics.mp_tac(at("le_bits_bound", ["3", source, p])),
      calc(),
      @tactics.disch_tac,
      @tactics.repeat_tac(@class.cond_cases_tac),
      @tactics.first(@list.List([solve(@int.asm_arith_tac), arw([])])),
    ]),
  )
  let _ = lemma(
    "zcl_size",
    common +
    "∀ n : Num, LENGTH(cl_lengths(input,p,n)) == 19 && ALL((x : Num) => x <= 7,cl_lengths(input,p,n))",
    seq([
      rw([thm("cl_lengths"), l("LENGTH_LIST_OF_SEQ"), @equal.gsym(l("ALL_EL"))]),
      strip(),
      asimp([l("EL_LIST_OF_SEQ"), thm("zcl_bound")]),
    ]),
  )
  let cz = lemma(
    "zcl_empty",
    "∀ xs : \{ns}, " + common + "∀ j : Num, cl_width(xs,input,p,0,j) == 0",
    seq([@lists.list_induct_tac, rw([thm("cl_width")])]),
  )
  let _ = lemma(
    "zcl_succ",
    "∀ xs : \{ns}, ∀ i : Num, " +
    common +
    "∀ j : Num, zdistinct(xs) && i < LENGTH(xs) → cl_width(xs,input,p,SUC(i),j) == (if EL(i,xs) == j {le_bits(input,p+3*i,3)} else {cl_width(xs,input,p,i,j)})",
    seq([
      @lists.list_induct_tac,
      rw([l("LENGTH"), arith("∀ i : Num, !(i < 0)")]),
      gen(),
      @tactics.struct_cases_tac(@bool.spec(tm(i), @nums.thm("num_CASES"))),
      rw([
        thm("zdistinct"),
        l("EL"),
        l("TL"),
        l("HD"),
        thm("cl_width"),
        @nums.thm("NOT_SUC"),
        arith("∀ i : Num, SUC(i)-1 == i"),
        @arith.thm("LT_SUC"),
        @arith.thm("ADD_CLAUSES"),
        @arith.thm("MULT_CLAUSES"),
        arith("∀ p : Num, ∀ i : Num, p+(3*i+3) == p+3+3*i"),
      ]),
      strip(),
      asimp([]),
      @class.asm_cases_tac(tm("\{h} == \{j}")),
      arw([]),
      rw([cz, arith("∀ p : Num, ∀ n : Num, p+(3+3*n) == p+3+3*n")]),
      @class.cond_cases_tac,
      arw([]),
      @meson.asm_meson_tac(ths([l("MEM_EL")])),
    ]),
  )
  let _ = lemma(
    "zcl_blank",
    "∀ ws : \{ws_ty}, " +
    common +
    "zzero(ws,320,19) → zlens(ws,320,cl_lengths(input,p,0))",
    seq([
      rw([
        thm("zzero"),
        thm("zlens"),
        thm("cl_lengths"),
        l("LENGTH_LIST_OF_SEQ"),
      ]),
      strip(),
      asimp([l("EL_LIST_OF_SEQ")]),
      rw([thm("cl_order"), thm("cl_width")]),
    ]),
  )
  let _ = lemma(
    "zcl_step",
    "∀ ws : \{ws_ty}, " +
    common +
    "∀ i : Num, i < 19 && LENGTH(ws) == 1022 && zlens(ws,320,cl_lengths(input,p,i)) → zlens(list_update(ws,320+cl_formula(i),word(le_bits(input,p+3*i,3))),320,cl_lengths(input,p,i+1))",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      get_fact("zcl_order", [i]),
      have("320+EL(\{i},cl_order)<1022", seq([arw([]), @int.asm_arith_tac])),
      @tactics.strip_assume_tac(thm("zcl_permutation")),
      both([thm("zlens"), thm("cl_lengths"), l("LENGTH_LIST_OF_SEQ")]),
      strip(),
      specialize_index(j, name="j"),
      get_fact(
        "zcl_succ",
        ["cl_order", i, source, p, j],
        tac=arw([thm("rfc_table_sizes")]),
      ),
      both([@equal.gsym(@arith.thm("ADD1"))]),
      @tactics.first_x_assum(t => {
        if @logic.eq_of(@kernel.concl(t), "EL") {
          @tactics.mp_tac(t)
        } else {
          @tactics.no_tac
        }
      }),
      asimp([
        thm("zscratch_write"),
        l("EL_LIST_OF_SEQ"),
        arith("∀ i : Num, ∀ j : Num, (320+j == 320+i) == (i==j)"),
      ]),
      @class.cond_cases_tac,
      arw([]),
    ]),
  )
  ignore(xs)
}

///|
fn cl_select() -> Unit raise {
  let pick = lemma(
    "zpick_raw",
    "∀ x : Word[32], ∀ y : Word[32], ∀ c : Word[32], (if c == word(0) { \{i32("y")} } else { \{i32("x")} }) == \{i32("zpick(x,y,!(c == word(0)))")}",
    seq([
      gen(),
      rw([thm("zpick")]),
      @class.bool_cases_tac(tm("(c : Word[32]) == word(0)")),
      rw([]),
    ]),
  )
  let rule = @kernel.inst_rule(
    @list.List([
      (tm(i32("x1")), tm("(x : Value)")),
      (tm(i32("y1")), tm("(y : Value)")),
    ]),
    @bool.spec_all(thm("zselect")),
  )
  @logic.record(
    "zselect_raw",
    @bool.gen_all(@simp.rewrite_rule(ths([pick]))(rule)),
  )
  let k = "(word(k) : Word[32])"
  let half = "word_jushr(\{k},word(1))"
  let mid = "zpick(word_sub(word(9),\{half}),word_add(\{half},word(6)),!(word_and(\{k},word(1)) == word(0)))"
  let idx = "zpick(word_add(\{k},word(16)),zpick(\{mid},word(0),!(\{k} == word(3))),word_ult(\{k},word(3)))"
  let _ = lemma(
    "zcl_index",
    "∀ k : Num, k < 19 → \{idx} == word(cl_formula(k))",
    seq([
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw([thm("zpick"), thm("cl_formula")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      calc(),
      rw([]),
    ]),
  )
}

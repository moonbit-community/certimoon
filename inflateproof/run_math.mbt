///|
fn run_math() -> Unit raise {
  let l = @lists.thm
  let lens = "(lens : \{ns})"
  let vars = "∀ lens : \{ns}, ∀ j : Num, "
  let all = "ALL((x : Num) => x <= 15,lens)"
  def(
    "zrun_bits", "zrun_bits(j) == (if j < 16 { 0 } else { if j == 16 { 2 } else { if j == 17 { 3 } else { 7 } } })",
  )
  def(
    "zrun_base", "zrun_base(j) == (if j < 16 { 1 } else { if j == 18 { 11 } else { 3 } })",
  )
  def(
    "zrun_value", "zrun_value(lens,j) == (if j < 16 { j } else { if j == 16 { zprev(lens) } else { 0 } })",
  )
  let j = "(word(j) : Word[32])"
  let a = "\{j} == word(16)"
  let b = "\{j} == word(17)"
  let c = "\{j} == word(18)"
  let lit = "word_ult(\{j},word(16))"
  let bits = "zpick(zpick(word(2),zpick(word(3),word(7),\{b}),\{a}),word(0),word_uge(\{j},word(16)))"
  let base = "zpick(word(1),zpick(word(11),word(3),\{c}),\{lit})"
  let value = "zpick(\{j},zpick(word(zprev(lens)),word(0),\{a}),\{lit})"
  let _ = lemma(
    "zrun_select",
    "∀ j : Num, j < 19 → (∀ lens : \{ns}, \{bits} == word(zrun_bits(j)) && \{base} == word(zrun_base(j)) && \{value} == word(zrun_value(lens,j)) && zrun_bits(j) <= 7 && 1 <= zrun_base(j) && zrun_base(j)+EXP(2,zrun_bits(j)) <= 139)",
    seq([
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw(["zrun_bits", "zrun_base", "zrun_value", "zpick"].map(thm)),
      @tactics.conv_tac(@words.word_reduce_conv),
      calc(),
      rw([]),
    ]),
  )
  let _ = lemma(
    "zprev_bound",
    "∀ lens : \{ns}, \{all} → zprev(lens) <= 15",
    seq([
      rw([thm("zprev"), @equal.gsym(l("ALL_EL"))]),
      strip(),
      @class.cond_cases_tac,
      @tactics.try_tac(solve(@int.asm_arith_tac)),
      have("LENGTH(\{lens})-1 < LENGTH(lens)", @int.asm_arith_tac),
      have(
        "!(\{lens} == NIL)",
        seq([
          @tactics.disch_tac,
          @logic.subst_only("lens"),
          both([l("LENGTH")]),
          @int.asm_arith_tac,
        ]),
      ),
      asimp([l("LAST_EL")]),
    ]),
  )
  let _ = lemma(
    "zrun_width",
    vars + "\{all} → zrun_value(lens,j) <= 15",
    seq([
      strip(),
      get_fact("zprev_bound", [lens], tac=arw([])),
      rw([thm("zrun_value")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @int.asm_arith_tac,
    ]),
  )
  let result = "if j == 16 && LENGTH(lens) == 0 || !(p+zrun_bits(j) <= 8*LENGTH(input)) { (0,0,0) } else { (p+zrun_bits(j),zrun_base(j)+le_bits(input,p,zrun_bits(j)),zrun_value(lens,j)) }"
  let _ = lemma(
    "zrun_fields",
    vars +
    "∀ input : \{bs}, ∀ p : Num, j < 19 && !(p == 0) && p <= 8*LENGTH(input) → length_run(input,lens,j,p) == (\{result})",
    seq([
      strip(),
      have(
        "(j : Num) < 16 || j == 16 || j == 17 || j == 18", @int.asm_arith_tac,
      ),
      @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
      @tactics.try_tac(
        seq([have("!((j : Num) == 16)", @int.asm_arith_tac), @tactics.all_tac]),
      ),
      arw(
        [
          "length_run", "in_bits", "zrun_value", "zrun_base", "zrun_bits", "zprev",
          "le_bits",
        ].map(thm) +
        [@arith.thm("ADD_CLAUSES")],
      ),
      calc(),
      arw([]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
      @int.asm_arith_tac,
    ]),
  )
  let end_ = "∀ n : Num, ∀ target : Num, ∀ tree : \{ns}, ∀ input : \{bs}, ∀ p : Num, ∀ lens : \{ns}, "
  let _ = lemma(
    "zexpand_end",
    end_ +
    "LENGTH(lens) == target → expand(n,target,tree,input,p,lens) == (p,lens)",
    seq([@nums.induct_tac, strip(), arw([thm("expand")])]),
  )
  let _ = lemma(
    "zprev_snoc",
    vars + "zprev(APPEND(lens,[j])) == j",
    seq([
      rw([
        thm("zprev"),
        l("LAST_APPEND"),
        l("LAST"),
        l("LENGTH_APPEND"),
        l("LENGTH"),
        l("NOT_CONS_NIL"),
        arith("∀ i : Num, !(i+SUC(0)==0)"),
      ]),
    ]),
  )
  let _ = lemma(
    "zlen_snoc",
    "∀ ws : \{ws_ty}, " +
    vars +
    "zlens(ws,0,lens) && LENGTH(lens) < LENGTH(ws) → zlens(list_update(ws,LENGTH(lens),word(j)),0,APPEND(lens,[j]))",
    seq([
      rw([
        thm("zlens"),
        l("LENGTH_APPEND"),
        l("LENGTH"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      strip(),
      asimp([thm("zscratch_write"), l("EL_APPEND")]),
      @class.cond_cases_tac,
      arw([@arith.thm("SUB_REFL"), @arith.thm("LT_REFL"), l("EL"), l("HD")]),
      have("(j' : Num) < LENGTH(\{lens})", @int.asm_arith_tac),
      asimp([]),
    ]),
  )
}

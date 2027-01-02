// The field reader claims a fresh byte only when the reservoir is
// empty. An exit preserves the partial value exactly on starvation.

///|
fn sd_fstep(
  k : String,
  u : String,
  r : String,
  w : String,
  g : String,
  a : String,
  t : String,
) -> String {
  let mask = "word_sub(word_jshl(word(1),\{t}),word(1))"
  let acc = "word_or(\{a},word_jshl(word_and(\{r},\{mask}),\{g}))"
  "sd_fread(\{k},need,len,input,\{u},word_jushr(\{r},\{t}),word_sub(\{w},\{t}),\{acc},word_add(\{g},\{t}))"
}

///|
fn sd_field_rules() -> Unit raise {
  let n = word("need")
  let g = word("g")
  let w = word("w")
  let diff = "word_sub(need,g)"
  def(
    "sd_fpart",
    "sd_fpart(\{n},\{g},\{w}) == (if word_ugt(\{diff},w) { w } else { \{diff} })",
  )
  let ty = "Word[32],Word[32],Word[32],Word[32],Word[32]"
  let fn_ty = "(Num,Word[32],Word[32],\{bs},\{ty}) -> (\{ty})"
  let argv = "need,len,input,u,r,w,a,g"
  let finished = "(u,r,w,a,g)"
  let stop = "word_ule(need,g) || (w == word(0) && len == u)"
  let empty = sd_fstep(
    "k", "word_add(u,word(1))", "word_zx(EL(val(u),input))", "word(8)", "g", "a",
    "sd_fpart(need,g,word(8))",
  )
  let more = sd_fstep("k", "u", "r", "w", "g", "a", "sd_fpart(need,g,w)")
  let eqs = "(sd_fread : \{fn_ty})(0,\{argv}) == \{finished} && sd_fread(SUC(k),\{argv}) == " +
    "(if \{stop} { \{finished} } else if w == word(0) { \{empty} } else { \{more} })"
  @logic.record(
    "sd_fread",
    @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(tm(eqs)),
    kind="definition",
  )
  let all = "∀ k : Num, ∀ need : Word[32], ∀ len : Word[32], ∀ input : \{bs}, ∀ u : Word[32], ∀ r : Word[32], ∀ w : Word[32], ∀ a : Word[32], ∀ g : Word[32], "
  let _ = lemma(
    "sd_fread_stop",
    all + "\{stop} → sd_fread(k,\{argv}) == \{finished}",
    seq([@nums.induct_tac, gen, @tactics.disch_tac, arw([thm("sd_fread")])]),
  )
  let _ = lemma(
    "sd_fread_more",
    all +
    "0 < k && !word_ule(need,g) && !(w == word(0) && len == u) → sd_fread(k,\{argv}) == " +
    "(if w == word(0) { \{empty.replace_all(old="sd_fread(k,",new="sd_fread(k-1,")} } else { \{more.replace_all(old="sd_fread(k,",new="sd_fread(k-1,")} })",
    seq([
      @nums.induct_tac,
      rw([arith("!(0 < 0)"), @arith.thm("SUC_SUB1")]),
      strip,
      arw([thm("sd_fread")]),
    ]),
  )
  let _ = lemma(
    "sd_fpart_progress",
    "∀ need : Word[32], ∀ g : Word[32], ∀ w : Word[32], val(g) < val(need) && !(w == word(0)) → val(g) < val(word_add(g,sd_fpart(need,g,w))) && val(word_add(g,sd_fpart(need,g,w))) <= val(need)",
    seq([
      gen,
      rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
      strip,
      @logic.have("val(\{g}) <= val(\{n})", @int.asm_arith_tac),
      @tactics.mp_tac(@bool.ispec(tm(n), @words.thm("VAL_BOUND"))),
      @tactics.mp_tac(at("val_add_nowrap", [g, "sd_fpart(\{n},\{g},\{w})"])),
      @simp.asm_simp_tac(
        ths([
          @words.thm("DIMINDEX_32"),
          thm("sd_fpart"),
          thm("val_ugt"),
          thm("val_sub_nowrap"),
        ]),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @class.cond_cases_tac,
      @simp.asm_simp_tac(ths([thm("val_sub_nowrap")])),
      @int.asm_arith_tac,
    ]),
  )
}

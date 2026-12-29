// After level i, each positive depth through i has its initial canonical
// code. Later the symbol loop advances exactly one of these cursors.

///|
fn slot_rules() -> Unit raise {
  let l = @lists.thm
  let ls = width_ls
  let s = fast_slots
  let i = width_i
  let d = width_d
  let j = "(j : Num)"
  let vars = "∀ ls : List[Num], ∀ i : Num, ∀ slots : \{word_list}, "
  def("enc_initial_codes","enc_initial_codes(\{ls},\{i},\{s}) == (LENGTH(slots) == 16 && "+
    "(∀ j : Num, 1 <= j && j <= i → EL(j,slots) == word(first(ls,j))))")
  def("enc_code_cursors","enc_code_cursors(\{ls},\{i},\{d},\{s}) == (LENGTH(slots) == 16 && "+
    "(∀ j : Num, 1 <= j && j <= d → EL(j,slots) == word(enc_next_code(ls,i,j))))")
  let _ = lemma("enc_initial_start","∀ ls : List[Num], ∀ slots : \{word_list}, "+
    "LENGTH(slots) == 16 → enc_initial_codes(ls,0,slots)",
    seq([rw([thm("enc_initial_codes")]),strip(),arw([]),@int.asm_arith_tac]))
  let _ = lemma("enc_initial_step",vars+"enc_initial_codes(ls,i,slots) && i < 15 → "+
    "enc_initial_codes(ls,SUC(i),list_update(slots,SUC(i),word(first(ls,SUC(i)))))",
    seq([rw([thm("enc_initial_codes"),thm("enc_update_length")]),strip(),arw([]),
      have("SUC(\{i}) < LENGTH(\{s})",@int.asm_arith_tac),@class.asm_cases_tac(tm("\{j} == SUC(\{i})")),
      asimp([thm("el_list_update"),thm("el_list_update_other")]),
      @tactics.first_assum(@tactics.match_mp_tac),@int.asm_arith_tac]))
  let _ = lemma("enc_cursor_start","∀ ls : List[Num], ∀ d : Num, ∀ slots : \{word_list}, "+
    "enc_initial_codes(ls,d,slots) → enc_code_cursors(ls,0,d,slots)",
    seq([rw([thm("enc_initial_codes"),thm("enc_code_cursors"),thm("enc_next_code"),thm("count"),thm("widths_take"),
      l("FILTER"),l("LENGTH"),@arith.thm("ADD_CLAUSES")]),strip(),arw([]),@class.cond_cases_tac,arw([@arith.thm("ADD_CLAUSES")]),
      @tactics.first_assum(@tactics.match_mp_tac),arw([]),@int.asm_arith_tac]))
}

///|
let slot_arrays = "APPEND(\{width_bins},\{fast_slots})"

///|
fn slot_mem(s : String) -> String {
  width_mem("APPEND(\{width_bins},\{s})")
}

///|
fn slot_access() -> Unit raise {
  let l = @lists.thm
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let c = width_c
  let x = as_word("x")
  let j = "(j : Num)"
  let p = "word_add(counts,word_jshl(word(j),word(2)))"
  let mem = region(slot_mem(fast_slots))
  let rest = region(stars([width_entry],frame))
  let params = [v,lc,c,slot_arrays,rest,as_word("word(\{j})"),"0"]
  let load = @equal.beta_rule(at("st_arr_load_offset",params+["0"]))
  let store = @equal.beta_rule(at("st_arr_store_offset",params+["64",x]))
  let update = at("enc_cl_update",[width_bins,fast_slots,j,x])
  let lengths = [l("LENGTH_APPEND"),@class.thm("ETA_AX"),@arith.thm("ADD_CLAUSES")]
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ counts : Word[32], ∀ lens : Word[32], ∀ ls : List[Num], "+
    "∀ bins : \{word_list}, ∀ slots : \{word_list}, ∀ fp : \{rty}, ∀ j : Num, "
  let req = "val(counts)+128 <= 4294967296 && LENGTH(bins) == 16 && LENGTH(slots) == 16 && j < 16 → "
  let _ = lemma("enc_level_read",vars+req+"sl_triple(st(APPEND(v,\{values([p])}),l,\{mem}),[Load(T_i32,NONE,0,0)],"+
    "st(APPEND(v,\{values(["EL(j,bins)"])}),l,\{mem}))",
    seq([strip(),@tactics.mp_tac(load),val_words_tac(),arw(lengths),calc(),arw(lengths+[l("EL_APPEND")]),
      have("\{j} < 32",@int.asm_arith_tac),arw([])]))
  let _ = lemma("enc_level_write",vars+"∀ x : Word[32], "+req+
    "sl_triple(st(APPEND(v,\{values([p,x])}),l,\{mem}),[Store(T_i32,NONE,0,64)],"+
    "st(v,l,\{region(slot_mem("list_update(slots,j,x)"))}))",
    seq([strip(),@tactics.mp_tac(store),@tactics.mp_tac(update),val_words_tac(),arw(lengths),calc(),
      have("\{j}+16 < 32",@int.asm_arith_tac),@tactics.disch_tac,arw([])]))
}

///|
let slot_bases : String = "\{width_limit} && LENGTH(\{width_bins}) == 16 && "+
  "enc_histogram(\{width_ls},d,bins)"

///|
let slot_scope : String = width_scope+"∀ v6 : Word[32], ∀ bins : \{word_list}, ∀ rp : \{sassn}, "

///|
fn slot_regs(i : String) -> Array[String] {
  width_params+["word(SUC(\{i}))",as_word("v6"),"v7","word(enc_used(\{width_ls}))","word(code_space(ls,\{i}))",zero,zero,zero]
}

///|
fn slot_state(test_ : String,done? : Bool = false) -> String {
  let i = width_i
  let step = if done {"i == d"} else {"i < d"}
  state_lambda+"vs == NIL && (∃ i : Num, ∃ slots : \{word_list}, ∃ v7 : Word[32], "+
    "lc == \{values(slot_regs(i))} && \{slot_bases} && \{step} && (\{test_}) && LENGTH(slots) == 16 && "+
    "enc_initial_codes(\{width_ls},i,slots) && \{slot_mem(fast_slots)}(h))"
}

///|
fn slot_pass() -> Fragment raise {
  let w = @words.thm
  let i = width_i
  let ls = width_ls
  let d = width_d
  let s = fast_slots
  let b = width_bins
  let op = std_ops("validate_and_assign_codes")
  let body = @basics.dest_list(@kernel.rand(op[7])).to_array()
  let advance = "list_update(\{s},SUC(\{i}),word(first(\{ls},SUC(i))))"
  let base = seq([get_fact("enc_initial_step",[ls,i,s],tac=seq([arw([]),@int.asm_arith_tac])),
    get_fact("enc_hist_info",[ls,d,b],tac=arw([])),have("SUC(\{i}) < 16",@int.asm_arith_tac),
    both([thm("wasm_bool_zero"),thm("val_ule"),@equal.gsym(w("WORD_ADD"))]),val_words_tac()])
  let carry = seq([both([thm("enc_slot_double"),thm("enc_space_step")]),asimp([thm("enc_update_length"),thm("enc_slot_double"),thm("enc_space_step"),
    @equal.gsym(w("WORD_ADD")),arith("∀ n : Num, n+1 == SUC(n)")]),arw([]),@int.asm_arith_tac])
  let back = seq([base,exs(["SUC(\{i})",advance]),carry])
  let end_ = seq([base,exs([advance]),have("\{d} == SUC(\{i})",@int.asm_arith_tac),
    @tactics.pop_assum(t=>both([t])),carry])
  let iter = fragment("level_step",slot_scope+"∀ r : Num, ","rp",slot_state("d-i == "+rank),body,
    slot_state("true",done=true),"CONS(\{slot_state("d-i < "+rank)},labs)",
    [@int.asm_arith_tac,seq([arw([thm("enc_update_length")]),@int.asm_arith_tac]),@int.arith_tac,back,end_],rules=["enc_level_write","enc_level_read"]+@logic.step_rules)
  let project = seq([strip(),arw([]),exs(["\{d}-\{i}"]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs([i,s,as_word("v7")]),arw([])])]))])
  let proof = iter.ranked("first_code_scan","r","15",slot_state("true"),project,project)
  @logic.record("enc_std_slots",@bool.gen_all(proof.safe),kind="theorem")
  std_record_bound("std_slots",proof)
  proof
}
